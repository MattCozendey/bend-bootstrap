import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nb
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_boots_host.bend as Bh
import ./lanes_lists.bend as Ll
import ./lanes_scans.bend as Sn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as F
import ./lanes_like.bend as L

# The host of the lane puts something
# ===================================
#
# The model has done its part, or nothing when the machine asked nothing. Here is what stays between the buffers of the two (Sim of ./lanes_like.bend)

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Is(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(m, b, i) == Me.Read(v, b, i) : Mu()}

def turned(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, h: Is(m, v, b, i)) -> Is(v, m, b, i):
  Equal.sym(Mu(), Me.Read(m, b, i), Me.Read(v, b, i), h)

def through(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, h: Is(m, v, b, i), g: Is(v, w, b, i)) -> Is(m, w, b, i):
  Equal.trans(Mu(), Me.Read(m, b, i), Me.Read(v, b, i), Me.Read(w, b, i), h, g)

# Longer buffers
# --------------

def both.read(+n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, h: S.Words.both(n, v, b, 0n, w, b, 0n), l: Yes(Nat.is_lt(U32.to_nat(i), n))) -> Is(v, w, b, i):
  %Ar.as.nat(i) : Is(v, w, b, _)
  Bh.both.at(n, U32.to_nat(i), v, b, 0n, w, l, h)

def longer.at(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, h: N.Longer(v, w, b), g: W.In(v, b, i)) -> Is(v, w, b, i):
  (+n, h1) = h
  (en, r) = h1
  (+k, g1) = g
  (ek, l) = g1
  +x : {k == n : U32} = K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, W.Size(v, b), Some{n}, Equal.sym(Mu(), W.Size(v, b), Some{k}, ek), en))
  both.read(U32.to_nat(n), v, w, b, i, r, Q.lt.nat(i, n, (%x : Yes(U32.is_lt(i, _)); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, k), l))))

def in.of.read(+m: Mm.Buffers, +b: U32, +i: U32, +y: U32, h: {Me.Read(m, b, i) == Some{y} : Mu()}) -> W.In(m, b, i):
  K.p2.snd({Sa.Raw(m, b, i) == Some{y} : Mu()}, W.In(m, b, i), Sa.raw.read(m, b, i, y, h))

def in.move.of(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, s: Sigma<&2, &2, U32, y => {Me.Read(v, b, i) == Some{y} : Mu()}>, e: Is(v, w, b, i)) -> W.In(w, b, i):
  (+y, h) = s
  in.of.read(w, b, i, y, Equal.trans(Mu(), Me.Read(w, b, i), Me.Read(v, b, i), Some{y}, turned(v, w, b, i, e), h))

def in.move(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, g: W.In(v, b, i), e: Is(v, w, b, i)) -> W.In(w, b, i):
  in.move.of(v, w, b, i, Sa.in.some(v, b, i, g), e)

# the last word of p of them that a code can read
def Last(+p: U32, +i: U32) -> Data:
  Sa.Alt({1n+U32.to_nat(i) == U32.to_nat(p) : Nat}, {i == 1073741823 : U32})

def le.of.nat(+a: U32, +b: U32, h: Gc.Le(U32.to_nat(a), U32.to_nat(b))) -> Yes(U32.is_le(a, b)):
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), Nt.le.to(a, b)) : Yes(_)
  h

def lt.of.nat(+a: U32, +b: U32, h: Gc.Lt(U32.to_nat(a), U32.to_nat(b))) -> Yes(U32.is_lt(a, b)):
  %Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nt.lt.to(a, b)) : Yes(_)
  h

def le.next(+i: U32, +q: U32, h: Yes(U32.is_lt(i, q)), +p: U32, e: {1n+U32.to_nat(i) == U32.to_nat(p) : Nat}) -> Yes(U32.is_le(p, q)):
  le.of.nat(p, q, (%e : Gc.Le(_, U32.to_nat(q)); K.lt.le(U32.to_nat(i), U32.to_nat(q), Q.lt.nat(i, q, h))))

def long.has(+w: Mm.Buffers, +b: U32, +p: U32, +i: U32, g: W.In(w, b, i), l: Last(p, i)) -> Sa.Long(w, b, p):
  (+q, g1) = g
  (eq, +lt) = g1
  match l:
    case Inl{e}:
      (q, (eq, Inl{le.next(i, q, K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, q), lt), p, e)}))
    case Inr{e}:
      (q, (eq, Inr{Nt.inc.le(1073741823, q, (%e : Yes(U32.is_lt(_, q)); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, q), lt)))}))

def big(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> Yes(U32.is_le(b, a)):
  le.of.nat(b, a, K.lt.not(U32.to_nat(a), U32.to_nat(b), (%Nt.lt.to(a, b) : {_ == False{} : Bool}; h)))

def le.both(+a: U32, +b: U32, +c: U32, h: Yes(U32.is_le(a, b)), g: Yes(U32.is_le(b, c))) -> Yes(U32.is_le(a, c)):
  le.of.nat(a, c, K.le.trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), Q.le.nat(a, b, h), Q.le.nat(b, c, g)))

# so a buffer is long when it has the last word
def less.last(b: Bool, +k: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +c: U32, +p: U32, +q: U32, +ek: {U32.to_nat(p) == 1n+k : Nat}, +e: {W.Size(v, c) == Some{q} : Mu()}, +l: Sa.Alt(Yes(U32.is_le(p, q)), Yes(U32.is_le(1073741824, q))), +s: {U32.is_lt(Gr.U(k), 1073741824) == b : Bool}, +t: {U32.to_nat(Gr.U(k)) == k : Nat},
  f: @+i: U32 -> Last(p, i) -> Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(p))) -> W.In(v, c, i) -> Is(v, w, c, i)) -> Sa.Long(w, c, p):
  match b:
    case True{}:
      +lt = {(%Equal.sym(Nat, U32.to_nat(p), 1n+k, ek) : Yes(Nat.is_lt(U32.to_nat(Gr.U(k)), _)); (%Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, t) : Yes(Nat.is_lt(_, 1n+k)); K.le.lt(k, 1n+k, K.le.refl(1n+k)))) : Yes(Nat.is_lt(U32.to_nat(Gr.U(k)), U32.to_nat(p)))}
      +la = {Inl{(%Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, t) : {1n+_ == U32.to_nat(p) : Nat}; Equal.sym(Nat, U32.to_nat(p), 1n+k, ek))} : Last(p, Gr.U(k))}
      +g = {(q, (e, K.and.i(U32.is_lt(Gr.U(k), 1073741824), U32.is_lt(Gr.U(k), q), s, Sa.long.lt(Gr.U(k), p, q, K.and.i(U32.is_lt(Gr.U(k), 1073741824), U32.is_lt(Gr.U(k), p), s, lt.of.nat(Gr.U(k), p, lt)), l)))) : W.In(v, c, Gr.U(k))}
      long.has(w, c, p, Gr.U(k), in.move(v, w, c, Gr.U(k), g, f(Gr.U(k))(la)(lt)(g)), la)
    case False{}:
      +x = {le.of.nat(Gr.U(k), p, (%Equal.sym(Nat, U32.to_nat(p), 1n+k, ek) : Gc.Le(U32.to_nat(Gr.U(k)), _); (%Equal.sym(Nat, U32.to_nat(Gr.U(k)), k, t) : Gc.Le(_, 1n+k); K.le.succ(k, k, K.le.refl(k))))) : Yes(U32.is_le(Gr.U(k), p))}
      +lp = {Q.lt.le.trans(1073741823, 1073741824, p, {==}, le.both(1073741824, Gr.U(k), p, big(Gr.U(k), 1073741824, s), x)) : Yes(U32.is_lt(1073741823, p))}
      +g = {(q, (e, K.and.i(True{}, U32.is_lt(1073741823, q), {==}, Sa.long.lt(1073741823, p, q, lp, l)))) : W.In(v, c, 1073741823)}
      long.has(w, c, p, 1073741823, in.move(v, w, c, 1073741823, g, f(1073741823)(Inr{{==}})(Q.lt.nat(1073741823, p, lp))(g)), Inr{{==}})

def less.of(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +c: U32, +p: U32, +en: {U32.to_nat(p) == n : Nat}, l: Sa.Alt({p == 0 : U32}, Sa.Long(v, c, p)), f: @+i: U32 -> Last(p, i) -> Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(p))) -> W.In(v, c, i) -> Is(v, w, c, i)) -> Sa.Alt({p == 0 : U32}, Sa.Long(w, c, p)):
  match n l:
    case 0n _:
      Inl{(%Ar.as.nat(p) : {_ == 0 : U32}; (%Equal.sym(Nat, U32.to_nat(p), 0n, en) : {Gr.U(_) == 0 : U32}; {==}))}
    case 1n++k Inl{e}:
      Inl{e}
    case 1n++k Inr{Tuple{+q, Tuple{e, l0}}}:
      Inr{less.last(U32.is_lt(Gr.U(k), 1073741824), k, v, w, c, p, q, en, e, l0, {==}, Fn.to(k, Nb.fits.le(Nu.n32(), k, U32.to_nat(p), (%Equal.sym(Nat, U32.to_nat(p), 1n+k, en) : Gc.Le(k, _); K.le.succ(k, k, K.le.refl(k))), Nt.to.fits(p))), f)}

# LEMMA
def less(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +c: U32, h: Sa.Less(m, v, c), +g: N.Longer(v, w, c)) -> Sa.Less(m, w, c):
  (+p, h1) = h
  (e, l) = h1
  (p, (e, less.of(U32.to_nat(p), v, w, c, p, {==}, l, +i => _ => _ => i1 => longer.at(v, w, c, i, g, i1))))
