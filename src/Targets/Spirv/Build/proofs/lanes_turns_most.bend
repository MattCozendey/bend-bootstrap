# The word of a lane without a host
# =================================
#
# Most of ./lanes_turns_begin.bend is 65536 + k for a lane that may have k pages at most. LEMMAS: it is the word of no host, and Md.Max gives k again.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/double.bend as Dou
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/grow.bend as Gw
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_make_numbers.bend as Mn
import ./lanes_now.bend as Nw

def Most(+k: Nat) -> U32:
  U32.add(65536, U32.from_nat(k))

def sum(+c: Nat, +k: Nat, +e: {65536 == Gr.U(c) : U32}) -> {Most(k) == Gr.U(Nat.add(c, k)) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(65536, _) == Gr.U(Nat.add(c, k)) : U32}
  %Equal.sym(U32, 65536, Gr.U(c), e) : {U32.add(_, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(c, k)), U32.add(Gr.U(c), Gr.U(k)), Gr.nat(c, k))

def twice(+c: Nat, +e: {65536 == Gr.U(c) : U32}) -> {131072 == Gr.U(Nat.add(c, c)) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(c, c)), U32.add(Gr.U(c), Gr.U(c)), Gr.nat(c, c)) : {131072 == _ : U32}
  %e : {131072 == U32.add(_, _) : U32}
  {==}

def below(+c: Nat, +k: Nat, +h: Li.Le(1n+k, c)) -> Li.Le(1n+Nat.add(c, k), Nat.add(c, c)):
  (%K.add.succ(c, k) : Li.Le(_, Nat.add(c, c)); K.le.mono(c, 1n+k, c, h))

def fits(+c: Nat, +k: Nat, +f: Nu.Fits(Nat.add(c, c)), +h: Li.Le(1n+k, c)) -> Nu.Fits(Nat.add(c, k)):
  N.fits.le(Nms.n32(), Nat.add(c, k), Nat.add(c, c), K.le.trans(Nat.add(c, k), 1n+Nat.add(c, k), Nat.add(c, c), K.le.succ(Nat.add(c, k), Nat.add(c, k), K.le.refl(Nat.add(c, k))), below(c, k, h)), f)

def plain(+c: Nat, +k: Nat, +e: {65536 == Gr.U(c) : U32}, +f: Nu.Fits(Nat.add(c, c)), +h: Li.Le(1n+k, c)) -> {U32.is_lt(Most(k), 65536) == False{} : Bool}:
  %Equal.sym(U32, Most(k), Gr.U(Nat.add(c, k)), sum(c, k, e)) : {U32.is_lt(_, 65536) == False{} : Bool}
  %Equal.sym(U32, 65536, Gr.U(c), e) : {U32.is_lt(Gr.U(Nat.add(c, k)), _) == False{} : Bool}
  Nu.lt.no(Nat.add(c, k), c, fits(c, k, f, h), N.fits.add(Nms.n32(), c, c, f), K.le.add(c, k))

def gives(+c: Nat, +k: Nat, +e: {65536 == Gr.U(c) : U32}, +f: Nu.Fits(Nat.add(c, c)), +h: Li.Le(1n+k, c)) -> {U32.is_eq(Most(k), 131072) == False{} : Bool}:
  %Equal.sym(U32, Most(k), Gr.U(Nat.add(c, k)), sum(c, k, e)) : {U32.is_eq(_, 131072) == False{} : Bool}
  %Equal.sym(U32, 131072, Gr.U(Nat.add(c, c)), twice(c, e)) : {U32.is_eq(Gr.U(Nat.add(c, k)), _) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Nat.add(c, k)), Gr.U(Nat.add(c, c))), Nat.is_eq(Nat.add(c, k), Nat.add(c, c)), False{}, Nu.eq(Nat.add(c, k), Nat.add(c, c), fits(c, k, f, h), f), K.lt.ne(Nat.add(c, k), Nat.add(c, c), K.le.lt(Nat.add(c, k), Nat.add(c, c), below(c, k, h))))

def less(+c: Nat, +k: Nat, +e: {65536 == Gr.U(c) : U32}, +f: Nu.Fits(Nat.add(c, c)), +h: Li.Le(1n+k, c)) -> {U32.to_nat(U32.sub(Most(k), 65536)) == k : Nat}:
  %Equal.sym(U32, Most(k), Gr.U(Nat.add(c, k)), sum(c, k, e)) : {U32.to_nat(U32.sub(_, 65536)) == k : Nat}
  %Equal.sym(U32, 65536, Gr.U(c), e) : {U32.to_nat(U32.sub(Gr.U(Nat.add(c, k)), _)) == k : Nat}
  %K.add.comm(k, c) : {U32.to_nat(U32.sub(Gr.U(_), Gr.U(c))) == k : Nat}
  Equal.trans(Nat, U32.to_nat(U32.sub(Gr.U(Nat.add(k, c)), Gr.U(c))), U32.to_nat(Gr.U(k)), k,
    Equal.cong(Word(Nms.n32()), Nat, w => U32.to_nat(U32{w}), Word.sub(Nms.n32(), N.from(Nms.n32(), Nat.add(k, c)), N.from(Nms.n32(), c)), N.from(Nms.n32(), k), N.sub(k, c, Nms.n32())),
    Nu.to(k, N.fits.le(Nms.n32(), k, Nat.add(c, c), K.le.trans(k, c, Nat.add(c, c), K.le.trans(k, 1n+k, c, K.le.succ(k, k, K.le.refl(k)), h), K.le.add(c, c)), f)))

# For the number 65536
# --------------------

def c.eq() -> {65536 == Gr.U(Nms.n65536()) : U32}:
  %N.u32.from(Nms.n65536()) : {65536 == _ : U32}
  Equal.sym(U32, U32.from_nat(Nms.n65536()), 65536, Gw.u32.from_nat.p65536())

def c.fits31() -> {N.fits(Nms.n31(), Nms.n65536()) == True{} : Bool}:
  %Gw.p65536.eq() : {N.fits(Nms.n31(), _) == True{} : Bool}
  N.fits.more(Nms.n17(), 14n, Q.times2(Nms.n16(), 1n), Dou.fits.times2(Nms.n16(), 1n, 1n, {==}))

def c.fits() -> Nu.Fits(Nat.add(Nms.n65536(), Nms.n65536())):
  %Q.twice(Nms.n65536()) : Nu.Fits(_)
  Q.fits.double(Nms.n65536(), Nms.n31(), c.fits31())

def c.le(+k: Nat, h: Gc.Le(k, Nw.Pages.all())) -> Li.Le(1n+k, Nms.n65536()):
  %Gw.p65536.eq() : Li.Le(1n+k, _)
  %Mn.most() : Li.Le(1n+k, _)
  h

# LEMMAS
def no.plain(+k: Nat, +h: Gc.Le(k, Nw.Pages.all())) -> {Md.Plain(Most(k)) == False{} : Bool}:
  plain(Nms.n65536(), k, c.eq(), c.fits(), c.le(k, h))

def no.host(+k: Nat, +h: Gc.Le(k, Nw.Pages.all())) -> {Md.Has.host(Most(k)) == False{} : Bool}:
  %Equal.sym(Bool, Md.Plain(Most(k)), False{}, no.plain(k, h)) : {Bool.or(_, Md.Gives(Most(k))) == False{} : Bool}
  gives(Nms.n65536(), k, c.eq(), c.fits(), c.le(k, h))

def max.is(+k: Nat, +h: Gc.Le(k, Nw.Pages.all())) -> {Md.Max(Most(k)) == k : Nat}:
  %Equal.sym(Bool, Md.Has.host(Most(k)), False{}, no.host(k, h)) : {Bool.pick(Nat, _, U32.to_nat(Md.Cap(Most(k))), U32.to_nat(U32.sub(Most(k), 65536))) == k : Nat}
  less(Nms.n65536(), k, c.eq(), c.fits(), c.le(k, h))
