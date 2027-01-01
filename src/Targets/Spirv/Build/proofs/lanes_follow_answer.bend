import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../shared/proofs/word.bend as Wp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice_zones.bend as Sz
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_host.bend as Bh
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_answer.bend as Sa
import ./lanes_follow.bend as F
import ./lanes_like_host.bend as Lh
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_gift.bend as Fg
import ./lanes_follow_grant.bend as Fr

# The answer of a host behind the way
# ===================================
#
# Tail.law of ./lanes_follow_way.bend: behind the way of the lane the model goes on, and the lane has to go on with it. So when the program asks for pages, somebody has to answer. LEMMA answer: there is such an answer, for each lane whose buffers have whole pages:
# with a host as many pages as the program asked for, or none when there is no room; without one the answer 0.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Size(+two: Nat) -> Nat:
  Sl.Slice.size(two)

# The buffers w
# -------------
# g are the buffers with their pages, and the answer is x
def Put(+g: Mm.Buffers, +x: U32) -> Mm.Buffers:
  Fr.Ready(Sv.Spirv.with_control(g, 5, 0), x)

def Ws(+x: U32) -> List<&2, Lo.Low>:
  Con{Lo.Low{5, 0}, Fr.Puts(x)}

def five.big(+g: Mm.Buffers, +b: Lo.Big(g)) -> Lo.Big(Sv.Spirv.with_control(g, 5, 0)):
  Lo.big.move(g, Sv.Spirv.with_control(g, 5, 0), b, W.size(g, 0, 5, 0, Sv.Spirv.with_control(g, 5, 0), 0, Lo.wrote(g, 5, 0, b, {==})))

def lows(+g: Mm.Buffers, +x: U32, +b: Lo.Big(g)) -> Lo.Lows(Ws(x), g, Put(g, x)):
  (Sv.Spirv.with_control(g, 5, 0), ({==}, (Lo.wrote(g, 5, 0, b, {==}), Fr.puts(Sv.Spirv.with_control(g, 5, 0), x, five.big(g, b)))))

def zero(+g: Mm.Buffers, +x: U32, +b: Lo.Big(g)) -> S.Control.is(Put(g, x), 0, 0):
  Fe.zero.after(Sv.Spirv.with_control(Sv.Spirv.with_control(g, 5, 0), 4, x), Fr.put.big(Sv.Spirv.with_control(g, 5, 0), x, five.big(g, b)))

def four(+g: Mm.Buffers, +x: U32, +b: Lo.Big(g)) -> S.Control.is(Put(g, x), 4, x):
  Fr.four(Sv.Spirv.with_control(g, 5, 0), x, five.big(g, b))

def five(+g: Mm.Buffers, +x: U32, +b: Lo.Big(g)) -> S.Control.is(Put(g, x), 5, 0):
  +g5 = Sv.Spirv.with_control(g, 5, 0)
  Equal.trans(Mu(), Me.Read(Put(g, x), 0, 5), Me.Read(g5, 0, 5), Some{0}, Fs.lows.off(Fr.Puts(x), g5, Put(g, x), 5, Fr.puts(g5, x, five.big(g, b)), ({==}, ({==}, ({==}, Unit{})))), W.there(g, 0, 5, 0, g5, Lo.wrote(g, 5, 0, b, {==})))

# g beside v: only the pages of the memory and of the arrays may be others
def Near(+v: Mm.Buffers, +g: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Mm.Buffers.at(g, 0) == Mm.Buffers.at(v, 0) : MB()}, {Mm.Buffers.at(g, 3) == Mm.Buffers.at(v, 3) : MB()}), Gc.And(Sa.Grows(v, g, 1), Sa.Grows(v, g, 2)))

def near.big(+v: Mm.Buffers, +g: Mm.Buffers, +b: Lo.Big(v), h: Near(v, g)) -> Lo.Big(g):
  (p, _) = h
  (a, _) = p
  Lo.big.move(v, g, b, Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(v, 0), a))

def zero.word(+v: Mm.Buffers, +g: Mm.Buffers, +j: U32, h: Near(v, g)) -> F.Word.same(v, g, j):
  (p, _) = h
  (a, _) = p
  Fr.word(v, g, j, a)

# a word that the host does not write
def off(+v: Mm.Buffers, +g: Mm.Buffers, +x: U32, +b: Lo.Big(g), +h: Near(v, g), +j: U32, o: Fs.Off(Ws(x), j)) -> F.Word.same(v, Put(g, x), j):
  Equal.trans(Mu(), Me.Read(Put(g, x), 0, j), Me.Read(g, 0, j), Me.Read(v, 0, j), Fs.lows.off(Ws(x), g, Put(g, x), j, lows(g, x, b), o), zero.word(v, g, j, h))

def far(+v: Mm.Buffers, +g: Mm.Buffers, +x: U32, +b: Lo.Big(g), +h: Near(v, g), +j: U32, +l: {U32.is_lt(j, 12) == False{} : Bool}) -> F.Word.same(v, Put(g, x), j):
  Equal.trans(Mu(), Me.Read(Put(g, x), 0, j), Me.Read(g, 0, j), Me.Read(v, 0, j), Lo.other(Ws(x), g, Put(g, x), 0, j, lows(g, x, b), (%Equal.sym(Bool, U32.is_lt(j, 12), False{}, l) : {Bool.not(_) == True{} : Bool}; {==})), zero.word(v, g, j, h))

# n words from i on, behind the words of the host
def words(n: Nat, +i: Nat, +v: Mm.Buffers, +g: Mm.Buffers, +x: U32, +b: Lo.Big(g), +h: Near(v, g), +hi: Gc.Le(12n, i), +f: {Nm.fits(Nu.n32(), Nat.add(i, n)) == True{} : Bool}) -> S.Words.both(n, v, 0, i, Put(g, x), 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +j = {Nat.add(i, p) : Nat}
      +fp = {Nm.fits.le(Nu.n32(), j, Nat.add(i, 1n+p), Ft.less(i, p, Nat.add(i, 1n+p), K.le.refl(Nat.add(i, 1n+p))), f) : {Nm.fits(Nu.n32(), j) == True{} : Bool}}
      (Equal.sym(Mu(), Me.Read(Put(g, x), 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), far(v, g, x, b, h, Gr.U(j), Ft.no.lt(j, 12n, fp, {==}, K.le.trans(12n, i, j, hi, K.le.add(i, p))))), words(p, i, v, g, x, b, h, hi, fp))

def rest.fits(s: Nat, +c: Nat, +f: {Nm.fits(Nu.n32(), s) == True{} : Bool}, +l: Gc.Le(c, s)) -> {Nm.fits(Nu.n32(), Nat.add(c, Nat.sub(s, c))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(c, Nat.sub(s, c)), s, K.le.sub(c, s, l)) : {Nm.fits(Nu.n32(), _) == True{} : Bool}
  f

def size.above(+two: Nat) -> Gc.Le(39n, Size(two)):
  K.le.add(39n, Nat.add(89n, Sl.Slice.links(two)))

# The buffers 1 and 2
# -------------------
def put.at(+g: Mm.Buffers, +x: U32, +b: Lo.Big(g), +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(Put(g, x), c) == Mm.Buffers.at(g, c) : MB()}:
  Fs.lows.at(Ws(x), g, Put(g, x), c, lows(g, x, b), n)

def grows(+v: Mm.Buffers, +g: Mm.Buffers, +x: U32, +b: Lo.Big(g), +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, h: Sa.Grows(v, g, c)) -> Sa.Grows(v, Put(g, x), c):
  match h:
    case Inl{e}:
      Inl{Equal.trans(MB(), Mm.Buffers.at(v, c), Mm.Buffers.at(g, c), Mm.Buffers.at(Put(g, x), c), e, Equal.sym(MB(), Mm.Buffers.at(Put(g, x), c), Mm.Buffers.at(g, c), put.at(g, x, b, c, n)))}
    case Inr{Tuple{+d, Tuple{+p, Tuple{Tuple{e1, e2}, le}}}}:
      Inr{(d, (p, ((e1, Equal.trans(MB(), Mm.Buffers.at(Put(g, x), c), Mm.Buffers.at(g, c), Some{Bh.Page(d, p)}, put.at(g, x, b, c, n), e2)), le)))}

def arrays(+v: Mm.Buffers, +w: Mm.Buffers, h: Sa.Grows(v, w, 2)) -> N.Arrays.stay(v, w):
  Sa.grown.stay(v, w, h)

# What the host puts
# ------------------
# LEMMA: with the sizes of the two buffers and the two parts about the answer, it is an answer of a host
def puts(+two: Nat, +v: Mm.Buffers, +g: Mm.Buffers, +x: U32, +n1: U32, +n2: U32, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +h: Near(v, g), +s1: {W.Size(v, 1) == Some{n1} : Mu()}, +s2: {W.Size(v, 2) == Some{n2} : Mu()},
  an: N.Answer.puts(v, Put(g, x)), kn: N.Pages.known(v, Put(g, x))) -> N.Break.puts(v, Put(g, x), two):
  (+a0, +a1) = h
  (a00, a03) = a0
  (+g1, +g2) = a1
  +b = {near.big(v, g, bv, h) : Lo.Big(g)}
  +w = Put(g, x)
  ((zero(g, x, b), (Sa.before(22n, v, w, 11n, Equal.sym(Mu(), Me.Read(w, 0, 11), Me.Read(v, 0, 11), off(v, g, x, b, h, 11, ({==}, ({==}, ({==}, ({==}, Unit{})))))), words(22n, 12n, v, g, x, b, h, {==}, {==})), ((an, kn),
    (Inr{st}, (words(3n, 35n, v, g, x, b, h, {==}, {==}), (words(Nat.sub(Size(two), 39n), 39n, v, g, x, b, h, {==}, rest.fits(Size(two), 39n, f, size.above(two))), (Inl{off(v, g, x, b, h, 34, ({==}, ({==}, ({==}, ({==}, Unit{})))))}, (Inl{off(v, g, x, b, h, 38, ({==}, ({==}, ({==}, ({==}, Unit{})))))},
      (Sa.grown(v, w, 1, n1, s1, grows(v, g, x, b, 1, {==}, g1)), (Sa.grown(v, w, 2, n2, s2, grows(v, g, x, b, 2, {==}, g2)), Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(g, 3), Mm.Buffers.at(v, 3), put.at(g, x, b, 3, {==}), a03))))))))))),
    arrays(v, w, grows(v, g, x, b, 2, {==}, g2)))

# How many pages
# --------------
# q is an answer for y more pages of a buffer with p of them, when it may have cap
def Fair(+p: U32, +y: U32, +cap: U32, +q: U32) -> Data:
  Gc.And(Gc.And(Yes(U32.is_le(p, q)), Yes(U32.is_le(q, cap))), Gc.And(Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q))), Gc.Alt({q == U32.add(p, y) : U32}, {U32.is_lt(U32.sub(cap, p), y) == True{} : Bool})))

def add.up(a: Nat, +b: Nat, +c: Nat, h: Gc.Le(b, c)) -> Gc.Le(Nat.add(a, b), Nat.add(a, c)):
  match a:
    case 0n:
      h
    case 1n+k:
      add.up(k, b, c, h)

def room(+p: U32, +y: U32, +cap: U32, +lp: Yes(U32.is_le(p, cap)), +e: {U32.is_lt(U32.sub(cap, p), y) == False{} : Bool}) -> Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(cap)):
  +l = {K.lt.not(U32.to_nat(U32.sub(cap, p)), U32.to_nat(y), (%Na.lt.to(U32.sub(cap, p), y) : {_ == False{} : Bool}; e)) : Gc.Le(U32.to_nat(y), U32.to_nat(U32.sub(cap, p)))}
  +l2 = {(%Wp.u32.sub.to_nat(cap, p, lp) : Gc.Le(U32.to_nat(y), _); l) : Gc.Le(U32.to_nat(y), Nat.sub(U32.to_nat(cap), U32.to_nat(p)))}
  (%K.le.sub(U32.to_nat(p), U32.to_nat(cap), Q.le.nat(p, cap, lp)) : Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), _); add.up(U32.to_nat(p), U32.to_nat(y), Nat.sub(U32.to_nat(cap), U32.to_nat(p)), l2))

def fair.if(r: Bool, +p: U32, +y: U32, +cap: U32, +lp: Yes(U32.is_le(p, cap)), +e: {U32.is_lt(U32.sub(cap, p), y) == r : Bool}) -> Sigma<&2, &2, U32, q => K.P2({Sv.Spirv.grown(Some{0n}, p, y, cap) == q : U32}, Fair(p, y, cap, q))>:
  match r:
    case True{}:
      (p, ((%Equal.sym(Bool, U32.is_le(p, cap), True{}, lp) : {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(cap, p), y), p, U32.add(p, U32.add(y, U32.from_nat(Sv.Spirv.least(0n, U32.to_nat(U32.sub(U32.sub(cap, p), y))))))), p) == p : U32};
          (%Equal.sym(Bool, U32.is_lt(U32.sub(cap, p), y), True{}, e) : {Bool.pick(U32, _, p, U32.add(p, U32.add(y, U32.from_nat(Sv.Spirv.least(0n, U32.to_nat(U32.sub(U32.sub(cap, p), y))))))) == p : U32}; {==})),
        ((Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p))), lp), (Inl{{==}}, Inr{e}))))
    case False{}:
      +l = {room(p, y, cap, lp, e) : Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(cap))}
      +q = U32.add(p, y)
      +eq = {Sz.add.nat(p, y, Nm.fits.le(Nu.n32(), Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(cap), l, Db.fits.u32(cap))) : {U32.to_nat(q) == Nat.add(U32.to_nat(p), U32.to_nat(y)) : Nat}}
      +lq = {Lh.le.of.nat(q, cap, (%Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(p), U32.to_nat(y)), eq) : Gc.Le(_, U32.to_nat(cap)); l)) : Yes(U32.is_le(q, cap))}
      (q, (Fg.some(0n, p, y, q, cap, Equal.trans(Nat, Nat.add(U32.to_nat(p), Nat.add(U32.to_nat(y), 0n)), Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), Nat.add(U32.to_nat(y), 0n), U32.to_nat(y), K.add.zero(U32.to_nat(y))), Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(p), U32.to_nat(y)), eq)), lq),
        ((Lh.le.of.nat(p, q, (%Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(p), U32.to_nat(y)), eq) : Gc.Le(U32.to_nat(p), _); K.le.add(U32.to_nat(p), U32.to_nat(y)))), lq), (Inr{(%Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(p), U32.to_nat(y)), eq) : Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), _); K.le.refl(Nat.add(U32.to_nat(p), U32.to_nat(y))))}, Inl{{==}}))))

def fair.of(+p: U32, +y: U32, +cap: U32, h: Sigma<&2, &2, U32, q => K.P2({Sv.Spirv.grown(Some{0n}, p, y, cap) == q : U32}, Fair(p, y, cap, q))>) -> Fair(p, y, cap, Sv.Spirv.grown(Some{0n}, p, y, cap)):
  (+q, h1) = h
  (e, f) = h1
  %Equal.sym(U32, Sv.Spirv.grown(Some{0n}, p, y, cap), q, e) : Fair(p, y, cap, _)
  f

# LEMMA: the host gives what the program asked for and nothing more, or it has no room
def fair(+p: U32, +y: U32, +cap: U32, +lp: Yes(U32.is_le(p, cap))) -> Fair(p, y, cap, Sv.Spirv.grown(Some{0n}, p, y, cap)):
  fair.of(p, y, cap, fair.if(U32.is_lt(U32.sub(cap, p), y), p, y, cap, lp, {==}))
