# The pages that the model takes in front of a turn
# =================================================
#
# For Turn.law of ./lanes_follow_way.bend. A turn of the first lane that looks how many pages there are, or asks for some, sees as many as the next round says
# (Turn.sees of ../../Machine/proofs/host/sure.bend). Hatted: what then holds of the buffers. LEMMA given: the round that says q pages gives them.
# LEMMA near: the machine is as like to the lane as before. LEMMA put: so it is when the lane has another number in the word 34. LEMMA half: a number of 16 bits for it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Bl
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Su
import ./lanes_lists.bend as Lc
import ./lanes_state.bend as S
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_host.bend as Lh
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_gift.bend as Fg
import ./lanes_follow_gave.bend as Fv
import ./lanes_follow_grant.bend as Gt
import ./lanes_follow_near.bend as Fn

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

# The number
# ----------

def Half(+x: U32) -> Word(16n):
  Nm.from(16n, U32.to_nat(x))

def U(+w: Word(32n)) -> U32:
  U32{w}

# LEMMA
def half(+x: U32, +l: Yes(U32.is_lt(x, 65536))) -> {U32{Sd.Word.pad(16n, 16n, Half(x))} == x : U32}:
  %Equal.sym(Word(32n), Sd.Word.pad(16n, 16n, Half(x)), Nm.from(32n, U32.to_nat(x)), Nm.pad(U32.to_nat(x), 16n, 16n, Bt.u32.lt_most.fits16(x, l))) : {U(_) == x : U32}
  Equal.sym(U32, x, U(Nm.from(32n, U32.to_nat(x))), Dv.U32.nat(x))

# What holds
# ----------

type Pr is Data:
  Pr{m: Mm.Buffers, z: Mm.Buffers}

def Wo(p: Pr, +i: U32) -> Data:
  match p:
    case Pr{+m, +z}:
      Sa.Alt(Yes(U32.is_eq(i, 34)), Sa.Is(z, m, 0, i))

def Hatted(+two: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +q: U32) -> Data:
  K.P2(Sa.All(~Pr, ~Wo, Pr{m, z}, Sl.Slice.size(two)), K.P2(S.Control.is(z, 34, q), K.P2(F.Pages(z, 1, q), K.P2(F.Size.same(m, z, 0), K.P2({Mm.Buffers.at(z, 2) == Mm.Buffers.at(m, 2) : Mbu()}, K.P2({Mm.Buffers.at(z, 3) == Mm.Buffers.at(m, 3) : Mbu()}, {Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}))))))

def all.refl(n: Nat, +m: Mm.Buffers) -> Sa.All(~Pr, ~Wo, Pr{m, m}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{{==}}, all.refl(p, m))

# LEMMA
def refl(+two: Nat, +m: Mm.Buffers, +q: U32, a: S.Control.is(m, 34, q), b: F.Pages(m, 1, q)) -> Hatted(two, m, m, q):
  (all.refl(Sl.Slice.size(two), m), (a, (b, ({==}, ({==}, ({==}, {==}))))))

def Put(+g: Mm.Buffers, +q: U32) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(g, 34, q), 35, 0)

def word.if(a: Bool, b: Bool, +m: Mm.Buffers, +g: Mm.Buffers, +q: U32, +i: U32, +ea: {U32.is_eq(i, 34) == a : Bool}, +eb: {U32.is_eq(i, 35) == b : Bool}, +w1: Fv.Wrote(g, 34, q, Sv.Spirv.with_control(g, 34, q)), +w2: Fv.Wrote(Sv.Spirv.with_control(g, 34, q), 35, 0, Put(g, q)), +e0: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}, +f: S.Control.is(m, 35, 0)) -> Wo(Pr{m, Put(g, q)}, i):
  match a b:
    case True{} _:
      Inl{ea}
    case False{} True{}:
      Inr{(%Equal.sym(U32, i, 35, Q.eq.of(i, 35, eb)) : Sa.Is(Put(g, q), m, 0, _); Equal.trans(Mu(), Me.Read(Put(g, q), 0, 35), Some{0}, Me.Read(m, 0, 35), W.there(Sv.Spirv.with_control(g, 34, q), 0, 35, 0, Put(g, q), w2), Equal.sym(Mu(), Me.Read(m, 0, 35), Some{0}, f)))}
    case False{} False{}:
      Inr{K.trans3(Mu(), Me.Read(Put(g, q), 0, i), Me.Read(Sv.Spirv.with_control(g, 34, q), 0, i), Me.Read(g, 0, i), Me.Read(m, 0, i), W.other(Sv.Spirv.with_control(g, 34, q), 0, 35, 0, Put(g, q), 0, i, w2, Fv.apart(35, i, eb)), W.other(g, 0, 34, q, Sv.Spirv.with_control(g, 34, q), 0, i, w1, Fv.apart(34, i, ea)), Gt.word(m, g, i, e0))}

def all.put(n: Nat, +m: Mm.Buffers, +g: Mm.Buffers, +q: U32, +w1: Fv.Wrote(g, 34, q, Sv.Spirv.with_control(g, 34, q)), +w2: Fv.Wrote(Sv.Spirv.with_control(g, 34, q), 35, 0, Put(g, q)), +e0: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}, +f: S.Control.is(m, 35, 0)) -> Sa.All(~Pr, ~Wo, Pr{m, Put(g, q)}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (word.if(U32.is_eq(Gr.U(p), 34), U32.is_eq(Gr.U(p), 35), m, g, q, Gr.U(p), {==}, {==}, w1, w2, e0, f), all.put(p, m, g, q, w1, w2, e0, f))

def put.at(+g: Mm.Buffers, +q: U32, +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, +w1: Fv.Wrote(g, 34, q, Sv.Spirv.with_control(g, 34, q)), +w2: Fv.Wrote(Sv.Spirv.with_control(g, 34, q), 35, 0, Put(g, q))) -> {Mm.Buffers.at(Put(g, q), c) == Mm.Buffers.at(g, c) : Mbu()}:
  Equal.trans(Mbu(), Mm.Buffers.at(Put(g, q), c), Mm.Buffers.at(Sv.Spirv.with_control(g, 34, q), c), Mm.Buffers.at(g, c), Sa.at.stays(Sv.Spirv.with_control(g, 34, q), 0, 35, 0, Put(g, q), c, w2, n), Sa.at.stays(g, 0, 34, q, Sv.Spirv.with_control(g, 34, q), c, w1, n))

def put.hat(+two: Nat, +m: Mm.Buffers, +g: Mm.Buffers, +q: U32, +lq: Yes(U32.is_lt(q, 65536)), +w1: Fv.Wrote(g, 34, q, Sv.Spirv.with_control(g, 34, q)), +w2: Fv.Wrote(Sv.Spirv.with_control(g, 34, q), 35, 0, Put(g, q)), +f: S.Control.is(m, 35, 0), +e0: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}, e2: {Mm.Buffers.at(g, 2) == Mm.Buffers.at(m, 2) : Mbu()}, e3: {Mm.Buffers.at(g, 3) == Mm.Buffers.at(m, 3) : Mbu()},
  s: {W.Size(g, 1) == Some{U32.mul(q, 16384)} : Mu()}, t: {Sa.Words.of(Mm.Buffers.at(g, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}) -> Hatted(two, m, Put(g, q), q):
  +a = Sv.Spirv.with_control(g, 34, q)
  +z = Put(g, q)
  (all.put(Sl.Slice.size(two), m, g, q, w1, w2, e0, f), (Equal.trans(Mu(), Me.Read(z, 0, 34), Me.Read(a, 0, 34), Some{q}, W.other(a, 0, 35, 0, z, 0, 34, w2, {==}), W.there(g, 0, 34, q, a, w1)),
    ((lq, Equal.trans(Mu(), W.Size(z, 1), W.Size(g, 1), Some{U32.mul(q, 16384)}, Equal.cong(Mbu(), Mu(), x => W.Size.of(x), Mm.Buffers.at(z, 1), Mm.Buffers.at(g, 1), put.at(g, q, 1, {==}, w1, w2)), s)),
      (K.trans4(Mu(), W.Size(z, 0), W.Size(a, 0), W.Size(g, 0), W.Size(m, 0), W.Size(m, 0), W.size(a, 0, 35, 0, z, 0, w2), W.size(g, 0, 34, q, a, 0, w1), Equal.cong(Mbu(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(m, 0), e0), {==}),
        (Equal.trans(Mbu(), Mm.Buffers.at(z, 2), Mm.Buffers.at(g, 2), Mm.Buffers.at(m, 2), put.at(g, q, 2, {==}, w1, w2), e2), (Equal.trans(Mbu(), Mm.Buffers.at(z, 3), Mm.Buffers.at(g, 3), Mm.Buffers.at(m, 3), put.at(g, q, 3, {==}, w1, w2), e3),
          Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(z, 1)), Sa.Words.of(Mm.Buffers.at(g, 1)), Sa.Words.of(Mm.Buffers.at(m, 1)), Equal.cong(Mbu(), Sa.Ws(), x => Sa.Words.of(x), Mm.Buffers.at(z, 1), Mm.Buffers.at(g, 1), put.at(g, q, 1, {==}, w1, w2)), t)))))))

def paged.made(d: Mm.Buffer, +m: Mm.Buffers, +q: U32) -> {Su.Paged(m, d, q) == Put(Gt.Given(m, 1, q, d), q) : Mm.Buffers}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def paged(+two: Nat, +m: Mm.Buffers, +d: Mm.Buffer, +q: U32, +lq: Yes(U32.is_lt(q, 65536)), +b: Lo.Big(m), +e: {Mm.Buffers.at(m, 1) == Some{d} : Mbu()}, +f: S.Control.is(m, 35, 0)) -> Hatted(two, m, Su.Paged(m, d, q), q):
  %Equal.sym(Mm.Buffers, Su.Paged(m, d, q), Put(Gt.Given(m, 1, q, d), q), paged.made(d, m, q)) : Hatted(two, m, _, q)
  +g = Gt.Given(m, 1, q, d)
  +e0 = {Gt.given.other(d, m, 1, q, 0, {==}) : {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}}
  +bg = {Lo.big.move(m, g, b, Equal.cong(Mbu(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(m, 0), e0)) : Lo.Big(g)}
  +w1 = {Lo.wrote(g, 34, q, bg, {==}) : Fv.Wrote(g, 34, q, Sv.Spirv.with_control(g, 34, q))}
  +a = Sv.Spirv.with_control(g, 34, q)
  +w2 = {Lo.wrote(a, 35, 0, Lo.big.move(g, a, bg, W.size(g, 0, 34, q, a, 0, w1)), {==}) : Fv.Wrote(a, 35, 0, Put(g, q))}
  put.hat(two, m, g, q, lq, w1, w2, f, e0, Gt.given.other(d, m, 1, q, 2, {==}), Gt.given.other(d, m, 1, q, 3, {==}), Gt.given.size(d, m, 1, q), Gt.given.words(d, m, 1, q, e))

# LEMMA
def given.if(b: Bool, +two: Nat, +m: Mm.Buffers, +d: Mm.Buffer, +most: U32, +p: U32, +q: U32, +eb: {Nat.is_eq(Nat.sub(U32.to_nat(q), U32.to_nat(p)), 0n) == b : Bool}, +eg: Yes(Md.Gives(most)), +lq: Yes(U32.is_lt(q, 65536)), +l: Yes(U32.is_le(p, q)), +bg: Lo.Big(m), +e: {Mm.Buffers.at(m, 1) == Some{d} : Mbu()}, +ep: {Sv.Spirv.pages(d) == p : U32}, +f: S.Control.is(m, 35, 0), +c: S.Control.is(m, 34, p), +pg: F.Pages(m, 1, p)) ->
  Hatted(two, m, Su.Given.if(Bool.not(b), m, Nat.sub(U32.to_nat(q), U32.to_nat(p)), most), q):
  match b:
    case True{}:
      +x = {(%K.le.sub(U32.to_nat(p), U32.to_nat(q), Q.le.nat(p, q, l)) : {U32.to_nat(p) == _ : Nat}; (%Equal.sym(Nat, Nat.sub(U32.to_nat(q), U32.to_nat(p)), 0n, K.eq.nat(Nat.sub(U32.to_nat(q), U32.to_nat(p)), 0n, eb)) : {U32.to_nat(p) == Nat.add(U32.to_nat(p), _) : Nat}; Equal.sym(Nat, Nat.add(U32.to_nat(p), 0n), U32.to_nat(p), K.add.zero(U32.to_nat(p))))) : {U32.to_nat(p) == U32.to_nat(q) : Nat}}
      +y = {K.trans3(U32, p, Gr.U(U32.to_nat(p)), Gr.U(U32.to_nat(q)), q, Equal.sym(U32, Gr.U(U32.to_nat(p)), p, Fg.back(p)), Equal.cong(Nat, U32, n => Gr.U(n), U32.to_nat(p), U32.to_nat(q), x), Fg.back(q)) : {p == q : U32}}
      %y : Hatted(two, m, m, _)
      refl(two, m, p, c, pg)
    case False{}:
      +k = {Nat.sub(U32.to_nat(q), U32.to_nat(p)) : Nat}
      %Equal.sym(Mbu(), Mm.Buffers.at(m, 1), Some{d}, e) : Hatted(two, m, Su.Given.at(_, m, k, most), q)
      %Equal.sym(U32, Sv.Spirv.pages(d), p, ep) : Hatted(two, m, Su.Paged(m, d, Sv.Spirv.grown(Some{k}, _, 0, Md.Cap(most))), q)
      %Equal.sym(Bool, Md.Gives(most), True{}, eg) : Hatted(two, m, Su.Paged(m, d, Sv.Spirv.grown(Some{k}, p, 0, Bool.pick(U32, _, 65535, most))), q)
      %Equal.sym(U32, Sv.Spirv.grown(Some{k}, p, 0, 65535), q, Fg.some(k, p, 0, q, 65535, K.le.sub(U32.to_nat(p), U32.to_nat(q), Q.le.nat(p, q, l)), Lh.le.of.nat(q, 65535, Lc.most(q, lq)))) : Hatted(two, m, Su.Paged(m, d, _), q)
      paged(two, m, d, q, lq, bg, e, f)
