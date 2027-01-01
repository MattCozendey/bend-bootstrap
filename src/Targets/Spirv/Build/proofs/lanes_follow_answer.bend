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
import ./lanes_like.bend as L
import ../../Machine/proofs/like_same.bend as Sk
import ./lanes_lists.bend as Lc
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_hat.bend as Fh
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_gift.bend as Fg
import ./lanes_follow_grant.bend as Fr

# The answer of a host behind the way
# ===================================
#
# Tail.law of ./lanes_follow_way.bend: behind the way of the lane the model goes on, and the lane has to go on with it. So when the program asks for pages, somebody has to answer. LEMMA answer: there is such an answer, for each lane whose buffers have whole pages:
# with a host as many pages as the program asked for, or none when there is no room; without one the answer 0. When the memory gets longer, its new words are those that the model has there (LEMMA memory).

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

# g beside v: only the memory and the pages of the arrays may be others
def Near(+v: Mm.Buffers, +g: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Mm.Buffers.at(g, 0) == Mm.Buffers.at(v, 0) : MB()}, {Mm.Buffers.at(g, 3) == Mm.Buffers.at(v, 3) : MB()}), Sa.Grows(v, g, 2))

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
  +lo: N.Longer(v, Put(g, x), 1), an: N.Answer.puts(v, Put(g, x)), kn: N.Pages.known(v, Put(g, x))) -> N.Break.puts(v, Put(g, x), two):
  (+a0, +g2) = h
  (+a00, a03) = a0
  +b = {near.big(v, g, bv, h) : Lo.Big(g)}
  +w = Put(g, x)
  ((zero(g, x, b), (Sa.before(22n, v, w, 11n, Equal.sym(Mu(), Me.Read(w, 0, 11), Me.Read(v, 0, 11), off(v, g, x, b, h, 11, ({==}, ({==}, ({==}, ({==}, Unit{})))))), words(22n, 12n, v, g, x, b, h, {==}, {==})), ((an, kn),
    (Inr{st}, (words(3n, 35n, v, g, x, b, h, {==}, {==}), (words(Nat.sub(Size(two), 39n), 39n, v, g, x, b, h, {==}, rest.fits(Size(two), 39n, f, size.above(two))), (Inl{off(v, g, x, b, h, 34, ({==}, ({==}, ({==}, ({==}, Unit{})))))}, (Inl{off(v, g, x, b, h, 38, ({==}, ({==}, ({==}, ({==}, Unit{})))))},
      (lo, (Sa.grown(v, w, 2, n2, s2, grows(v, g, x, b, 2, {==}, g2)), Equal.trans(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(g, 3), Mm.Buffers.at(v, 3), put.at(g, x, b, 3, {==}), a03))))))))))),
    (arrays(v, w, grows(v, g, x, b, 2, {==}, g2)), Equal.trans(Mu(), W.Size(w, 0), W.Size(g, 0), W.Size(v, 0), Lo.size(Ws(x), g, w, 0, lows(g, x, b)), Equal.cong(MB(), Mu(), d => W.Size.of(d), Mm.Buffers.at(g, 0), Mm.Buffers.at(v, 0), a00))))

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

# The answer of a host that gives
# -------------------------------
def page.at(d: Mm.Buffer, +v: Mm.Buffers, +b: U32, +q: U32) -> {Mm.Buffers.at(Fr.Given(v, b, q, d), b) == Some{Bh.Page(d, q)} : MB()}:
  match d:
    case Mm.Buffer{_, +ws, +cs}:
      W.with.same(v, b, Mm.Buffer{U32.mul(q, 16384), ws, cs})

def cap.is(+most: U32, +gv: {Md.Gives(most) == True{} : Bool}) -> {Md.Cap(most) == 65535 : U32}:
  %Equal.sym(Bool, Md.Gives(most), True{}, gv) : {Bool.pick(U32, _, 65535, most) == 65535 : U32}
  {==}

def below(+p: U32, +most: U32, +gv: {Md.Gives(most) == True{} : Bool}, l: Yes(U32.is_lt(p, 65536))) -> Yes(U32.is_le(p, Md.Cap(most))):
  %Equal.sym(U32, Md.Cap(most), 65535, cap.is(most, gv)) : Yes(U32.is_le(p, _))
  Lh.le.of.nat(p, 65535, Lc.most(p, l))

def small(+q: U32, +most: U32, +gv: {Md.Gives(most) == True{} : Bool}, l: Yes(U32.is_le(q, Md.Cap(most)))) -> Yes(U32.is_lt(q, 65536)):
  Lh.lt.of.nat(q, 65536, K.le.lt.lt(U32.to_nat(q), U32.to_nat(65535), U32.to_nat(65536), Q.le.nat(q, 65535, (%cap.is(most, gv) : Yes(U32.is_le(q, _)); l)), Q.lt.nat(65535, 65536, {==})))

# the pages of the memory: more of them or as many when the program asked for these, and else the host leaves them and their word
def Memory(+v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.Alt(Gc.And(S.Control.is(v, 3, 1), Yes(U32.is_le(p, q))), Gc.And(S.Control.is(v, 3, 2), Gc.And(F.Size.same(v, w, 1), F.Word.same(v, w, 34))))

# the numbers of the answer: the program asked for y more pages of b, which has p, and now there are q
def Nums(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, b => Sigma<&2, &2, U32, y => Sigma<&2, &2, U32, p => Sigma<&2, &2, U32, q => Gc.And(Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y))), Gc.And(Gc.And(F.Pages(v, b, p), F.Pages(w, b, q)),
    Gc.And(Gc.And(S.Control.is(w, 4, q), S.Control.is(w, 5, 0)), Gc.And({Sv.Spirv.grown(Some{0n}, p, y, Md.Cap(most)) == q : U32}, Memory(v, w, p, q)))))>>>>

# all that Tail.law needs of it
def Good(+two: Nat, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Break.puts(v, w, two), F.Puts(Md.Has.host(most), most, v, w)), Gc.And(F.Lots(True{}, most, v, w), Gc.Alt({Md.Has.host(most) == False{} : Bool}, Nums(most, v, w))))

def has.pages(+v: Mm.Buffers, +g: Mm.Buffers, +x: U32, +b: Lo.Big(g), +c: U32, +n: {U32.is_eq(c, 0) == False{} : Bool}, +q: U32, +l: Yes(U32.is_lt(q, 65536)), h: {W.Size(g, c) == Some{U32.mul(q, 16384)} : Mu()}) -> F.Pages(Put(g, x), c, q):
  (l, Equal.trans(Mu(), W.Size(Put(g, x), c), W.Size(g, c), Some{U32.mul(q, 16384)}, Lo.size(Ws(x), g, Put(g, x), c, lows(g, x, b)), h))

def size.of(+v: Mm.Buffers, +b: U32, +p: U32, +d: Mm.Buffer, +e: {Mm.Buffers.at(v, b) == Some{d} : MB()}, h: {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}) -> {Mm.Buffer.size(d) == U32.mul(p, 16384) : U32}:
  K.some.inj(U32, Mm.Buffer.size(d), U32.mul(p, 16384), Equal.trans(Mu(), Some{Mm.Buffer.size(d)}, W.Size(v, b), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, b), Some{Mm.Buffer.size(d)}, Bh.size.at(v, b, d, e)), h))

def longer(+v: Mm.Buffers, +b: U32, +p: U32, +q: U32, +d: Mm.Buffer, +e: {Mm.Buffers.at(v, b) == Some{d} : MB()}, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +l: Yes(U32.is_le(p, q)), h: {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}) -> Sa.Grows(v, Fr.Given(v, b, q, d), b):
  Inr{(d, (q, ((e, page.at(d, v, b, q)), (%Equal.sym(U32, Mm.Buffer.size(d), U32.mul(p, 16384), size.of(v, b, p, d, e, h)) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(q, 16384))); Q.le.nat(U32.mul(p, 16384), U32.mul(q, 16384), Fh.pages.le(p, q, lp, lq, l))))))}

def other(+v: Mm.Buffers, +b: U32, +q: U32, +d: Mm.Buffer, +c: U32, +n: {U32.is_eq(c, b) == False{} : Bool}) -> Sa.Grows(v, Fr.Given(v, b, q, d), c):
  Inl{Equal.sym(MB(), Mm.Buffers.at(Fr.Given(v, b, q, d), c), Mm.Buffers.at(v, c), Fr.given.other(d, v, b, q, c, n))}

def near.of(+v: Mm.Buffers, +b: U32, +q: U32, +d: Mm.Buffer, +n0: {U32.is_eq(0, b) == False{} : Bool}, +n3: {U32.is_eq(3, b) == False{} : Bool}, c: Sa.Grows(v, Fr.Given(v, b, q, d), 2)) -> Near(v, Fr.Given(v, b, q, d)):
  ((Fr.given.other(d, v, b, q, 0, n0), Fr.given.other(d, v, b, q, 3, n3)), c)

def more(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +y: U32, +p: U32, +q: U32, +f: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), +v3: S.Control.is(v, 3, b), +v4: S.Control.is(v, 4, y), +pv: F.Pages(v, b, p), pw: F.Pages(w, b, q), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +le: Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))) -> N.Answer.puts(v, w):
  (l, s) = pw
  Inr{(w5, Inl{(b, (v3, (f, ((q, (w4, s)), (q, (w4, (l, (y, (p, (v4, (pv, le)))))))))))})}

def granted(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +y: U32, +p: U32, +q: U32, +f: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), +v3: S.Control.is(v, 3, b), +v4: S.Control.is(v, 4, y), +pv: F.Pages(v, b, p), +pw: F.Pages(w, b, q), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +same: F.Word.same(v, w, F.Count(b)), +lq: Yes(U32.is_le(q, Md.Cap(most))),
  +le: Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q)))) -> F.Granted(most, v, w):
  (b, (y, (p, (q, ((f, (v3, v4)), ((pv, pw), ((w4, (w5, Inr{same})), (lq, le))))))))

def rest.of(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +y: U32, +p: U32, +q: U32, +f: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), +v3: S.Control.is(v, 3, b), +v4: S.Control.is(v, 4, y), +pv: F.Pages(v, b, p), +pw: F.Pages(w, b, q), +w4: S.Control.is(w, 4, q), +w5: S.Control.is(w, 5, 0), +lt: Gc.Alt({q == U32.add(p, y) : U32}, {U32.is_lt(U32.sub(Md.Cap(most), p), y) == True{} : Bool}),
  +gg: {Sv.Spirv.grown(Some{0n}, p, y, Md.Cap(most)) == q : U32}, +me: Memory(v, w, p, q)) -> Gc.And(F.Lots(True{}, most, v, w), Gc.Alt({Md.Has.host(most) == False{} : Bool}, Nums(most, v, w))):
  (Inr{(b, (y, (p, (q, ((v3, v4), ((pv, pw), lt))))))}, Inr{(b, (y, (p, (q, ((f, (v3, v4)), ((pv, pw), ((w4, w5), (gg, me))))))))})

def with.one(+two: Nat, +most: U32, +v: Mm.Buffers, +d: Mm.Buffer, +y: U32, +p: U32, +n2: U32, +q: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +v4: S.Control.is(v, 4, y),
  +pv: F.Pages(v, 1, p), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +lo: N.Longer(v, Put(Fr.Given(v, 1, q, d), q), 1), +gg: {Sv.Spirv.grown(Some{0n}, p, y, Md.Cap(most)) == q : U32}, h: Fair(p, y, Md.Cap(most), q)) -> Good(two, most, v, Put(Fr.Given(v, 1, q, d), q)):
  (+lp, +s1) = pv
  (h0, h1) = h
  (+l, +lq) = h0
  (+le, +lt) = h1
  +g = Fr.Given(v, 1, q, d)
  +w = Put(g, q)
  +sq = {small(q, most, gv, lq) : Yes(U32.is_lt(q, 65536))}
  +nr = {near.of(v, 1, q, d, {==}, {==}, other(v, 1, q, d, 2, {==})) : Near(v, g)}
  +b = {near.big(v, g, bv, nr) : Lo.Big(g)}
  +pw = {has.pages(v, g, q, b, 1, {==}, q, sq, Fr.given.size(d, v, 1, q)) : F.Pages(w, 1, q)}
  +w4 = {four(g, q, b) : S.Control.is(w, 4, q)}
  +w5 = {five(g, q, b) : S.Control.is(w, 5, 0)}
  +e4 = {off(v, g, q, b, nr, 34, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(v, w, 34)}
  +e8 = {off(v, g, q, b, nr, 38, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(v, w, 38)}
  +sm = {Equal.trans(Mu(), W.Size(w, 2), W.Size(g, 2), W.Size(v, 2), Lo.size(Ws(q), g, w, 2, lows(g, q, b)), Equal.cong(MB(), Mu(), a => W.Size.of(a), Mm.Buffers.at(g, 2), Mm.Buffers.at(v, 2), Fr.given.other(d, v, 1, q, 2, {==}))) : F.Size.same(v, w, 2)}
  ((puts(two, v, g, q, U32.mul(p, 16384), n2, f, bv, st, nr, s1, s2, lo, more(v, w, 1, y, p, q, Inl{{==}}, v3, v4, pv, pw, w4, w5, le), (p, (q, ((pv, pw), (l, Inr{Inr{Inr{((st, v3), e4)}}}))))),
      ((%Equal.sym(Bool, Md.Has.host(most), True{}, hh) : F.Answers(_, most, v, w); (Inr{granted(most, v, w, 1, y, p, q, Inl{{==}}, v3, v4, pv, pw, w4, w5, e4, lq, le)}, (Inr{(sm, e8)}, (p, (q, ((pv, pw), Inr{(Inr{((st, v3), e4)}, (l, lq))}))))))), (off(v, g, q, b, nr, 1, ({==}, ({==}, ({==}, ({==}, Unit{}))))), w5)),
    rest.of(most, v, w, 1, y, p, q, Inl{{==}}, v3, v4, pv, pw, w4, w5, lt, gg, Inl{(v3, l)}))

def with.two(+two: Nat, +most: U32, +v: Mm.Buffers, +d: Mm.Buffer, +y: U32, +p: U32, +p1: U32, +q: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 2), +v4: S.Control.is(v, 4, y),
  +pv: F.Pages(v, 2, p), +po: F.Pages(v, 1, p1), +e: {Mm.Buffers.at(v, 2) == Some{d} : MB()}, +gg: {Sv.Spirv.grown(Some{0n}, p, y, Md.Cap(most)) == q : U32}, h: Fair(p, y, Md.Cap(most), q)) -> Good(two, most, v, Put(Fr.Given(v, 2, q, d), q)):
  (+lp, +s2) = pv
  (+l1, +s1) = po
  (h0, h1) = h
  (+l, +lq) = h0
  (+le, +lt) = h1
  +g = Fr.Given(v, 2, q, d)
  +w = Put(g, q)
  +sq = {small(q, most, gv, lq) : Yes(U32.is_lt(q, 65536))}
  +nr = {near.of(v, 2, q, d, {==}, {==}, longer(v, 2, p, q, d, e, lp, sq, l, s2)) : Near(v, g)}
  +b = {near.big(v, g, bv, nr) : Lo.Big(g)}
  +pw = {has.pages(v, g, q, b, 2, {==}, q, sq, Fr.given.size(d, v, 2, q)) : F.Pages(w, 2, q)}
  +w4 = {four(g, q, b) : S.Control.is(w, 4, q)}
  +w5 = {five(g, q, b) : S.Control.is(w, 5, 0)}
  +e4 = {off(v, g, q, b, nr, 34, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(v, w, 34)}
  +e8 = {off(v, g, q, b, nr, 38, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(v, w, 38)}
  +pn = {has.pages(v, g, q, b, 1, {==}, p1, l1, Equal.trans(Mu(), W.Size(g, 1), W.Size(v, 1), Some{U32.mul(p1, 16384)}, Equal.cong(MB(), Mu(), a => W.Size.of(a), Mm.Buffers.at(g, 1), Mm.Buffers.at(v, 1), Fr.given.other(d, v, 2, q, 1, {==})), s1)) : F.Pages(w, 1, p1)}
  ((puts(two, v, g, q, U32.mul(p1, 16384), U32.mul(p, 16384), f, bv, st, nr, s1, s2, Sa.grown(v, w, 1, U32.mul(p1, 16384), s1, grows(v, g, q, b, 1, {==}, other(v, 2, q, d, 1, {==}))), more(v, w, 2, y, p, q, Inr{{==}}, v3, v4, pv, pw, w4, w5, le), (p1, (p1, ((po, pn), (Lh.le.of.nat(p1, p1, K.le.refl(U32.to_nat(p1))), Inl{{==}}))))),
      ((%Equal.sym(Bool, Md.Has.host(most), True{}, hh) : F.Answers(_, most, v, w); (Inr{granted(most, v, w, 2, y, p, q, Inr{{==}}, v3, v4, pv, pw, w4, w5, e8, lq, le)}, (Inl{(st, v3)}, (p1, (p1, ((po, pn), Inl{({==}, Inl{e4})}))))))), (off(v, g, q, b, nr, 1, ({==}, ({==}, ({==}, ({==}, Unit{}))))), w5)),
    rest.of(most, v, w, 2, y, p, q, Inr{{==}}, v3, v4, pv, pw, w4, w5, lt, gg, Inr{(v3, (Equal.trans(Mu(), W.Size(w, 1), W.Size(g, 1), W.Size(v, 1), Lo.size(Ws(q), g, w, 1, lows(g, q, b)), Equal.cong(MB(), Mu(), a => W.Size.of(a), Mm.Buffers.at(g, 1), Mm.Buffers.at(v, 1), Fr.given.other(d, v, 2, q, 1, {==}))), e4))}))

# The answer of nobody
# --------------------
def without(+two: Nat, +most: U32, +v: Mm.Buffers, +p1: U32, +n2: U32, +hh: {Md.Has.host(most) == False{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +po: F.Pages(v, 1, p1), +s2: {W.Size(v, 2) == Some{n2} : Mu()}) -> Good(two, most, v, Put(v, 0)):
  (+l1, +s1) = po
  +w = Put(v, 0)
  +nr = {(({==}, {==}), Inl{{==}}) : Near(v, v)}
  +w4 = {four(v, 0, bv) : S.Control.is(w, 4, 0)}
  +w5 = {five(v, 0, bv) : S.Control.is(w, 5, 0)}
  ((puts(two, v, v, 0, U32.mul(p1, 16384), n2, f, bv, st, nr, s1, s2, Sa.grown(v, w, 1, U32.mul(p1, 16384), s1, grows(v, v, 0, bv, 1, {==}, Inl{{==}})), Inr{(w5, Inr{(w4, (put.at(v, 0, bv, 1, {==}), put.at(v, 0, bv, 2, {==})))})}, (p1, (p1, ((po, has.pages(v, v, 0, bv, 1, {==}, p1, l1, s1)), (Lh.le.of.nat(p1, p1, K.le.refl(U32.to_nat(p1))), Inl{{==}}))))),
      ((%Equal.sym(Bool, Md.Has.host(most), False{}, hh) : F.Answers(_, most, v, w); (Inr{(w4, w5)}, (off(v, v, 0, bv, nr, 34, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (off(v, v, 0, bv, nr, 38, ({==}, ({==}, ({==}, ({==}, Unit{}))))), Equal.cong(MB(), Mu(), a => W.Size.of(a), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), put.at(v, 0, bv, 2, {==}))))))), (off(v, v, 0, bv, nr, 1, ({==}, ({==}, ({==}, ({==}, Unit{}))))), w5)),
    (Inl{hh}, Inl{hh}))

# One for each lane
# -----------------
def There(+two: Nat, +most: U32, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, w => Gc.And(Good(two, most, v, w), {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : MB()})>

def two.of(+two: Nat, +most: U32, +v: Mm.Buffers, +y: U32, +p: U32, +p1: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 2), +v4: S.Control.is(v, 4, y), +pv: F.Pages(v, 2, p), +po: F.Pages(v, 1, p1), d: Fr.There(v, 2, p)) -> There(two, most, v):
  (+l, +s2) = pv
  (+d0, d1) = d
  (+e, _) = d1
  +q = Sv.Spirv.grown(Some{0n}, p, y, Md.Cap(most))
  +g = Fr.Given(v, 2, q, d0)
  +e1 = {Fr.given.other(d0, v, 2, q, 1, {==}) : {Mm.Buffers.at(g, 1) == Mm.Buffers.at(v, 1) : MB()}}
  +b = {Lo.big.move(v, g, bv, Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(v, 0), Fr.given.other(d0, v, 2, q, 0, {==}))) : Lo.Big(g)}
  (Put(g, q), (with.two(two, most, v, d0, y, p, p1, q, gv, hh, f, bv, st, v3, v4, pv, po, e, {==}, fair(p, y, Md.Cap(most), below(p, most, gv, l))), Equal.trans(MB(), Mm.Buffers.at(Put(g, q), 1), Mm.Buffers.at(g, 1), Mm.Buffers.at(v, 1), put.at(g, q, b, 1, {==}), e1)))

# LEMMA: the program asked for y more pages of the arrays, or it has no host
def answer(h: Bool, +two: Nat, +most: U32, +v: Mm.Buffers, +y: U32, +hh: {Md.Has.host(most) == h : Bool}, +gv: {Md.Gives(most) == h : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), v3: Gc.Alt({h == False{} : Bool}, S.Control.is(v, 3, 2)), +v4: S.Control.is(v, 4, y), +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, pg: F.Paged.at(h, v)) -> There(two, most, v):
  match h v3 pg:
    case False{} _ Tuple{Tuple{+p, po}, Tuple{+n, s}}:
      (Put(v, 0), (without(two, most, v, p, n, hh, f, bv, st, po, s), put.at(v, 0, bv, 1, {==})))
    case True{} Inl{e} _:
      K.ft(There(two, most, v), e)
    case True{} Inr{v3} Tuple{Tuple{+p, po}, Tuple{+p2, +pv}}:
      two.of(two, most, v, y, p2, p, gv, hh, f, bv, st, v3, v4, pv, po, Fr.there(v, 2, p2, pv))

# More memory
# -----------
def raw.page(d: Mm.Buffer, +q: U32, +i: U32) -> {Sk.Raw.of(Some{Bh.Page(d, q)}, i) == Sk.Raw.of(Some{d}, i) : Mu()}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

# the new memory has the raw words of m
def raw.one(+m: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +q: U32, +i: U32, +e: {Mm.Buffers.at(m, 1) == Some{d} : MB()}, +b: Lo.Big(Fr.Given(v, 1, q, d))) -> {Sk.Raw(Put(Fr.Given(v, 1, q, d), q), 1, i) == Sk.Raw(m, 1, i) : Mu()}:
  %Equal.sym(MB(), Mm.Buffers.at(Put(Fr.Given(v, 1, q, d), q), 1), Some{Bh.Page(d, q)}, Equal.trans(MB(), Mm.Buffers.at(Put(Fr.Given(v, 1, q, d), q), 1), Mm.Buffers.at(Fr.Given(v, 1, q, d), 1), Some{Bh.Page(d, q)}, put.at(Fr.Given(v, 1, q, d), q, b, 1, {==}), page.at(d, v, 1, q))) : {Sk.Raw.of(_, i) == Sk.Raw(m, 1, i) : Mu()}
  %Equal.sym(MB(), Mm.Buffers.at(m, 1), Some{d}, e) : {Sk.Raw.of(Some{Bh.Page(d, q)}, i) == Sk.Raw.of(_, i) : Mu()}
  raw.page(d, q, i)

def opt.some(x: Mu(), y: Mu(), +k: U32, +e: {x == Some{k} : Mu()}, h: Sk.Opt(Sk.Else(x, None{}), y)) -> {y == Some{k} : Mu()}:
  (%e : Sk.Opt(Sk.Else(_, None{}), y); h)

# what the lane reads is what the model has
def reads(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +k: U32, +e: {Me.Read(v, 1, i) == Some{k} : Mu()}, h: Sk.Mem(Sk.Late{Nil{}, m, v}, i)) -> {Sk.Raw(m, 1, i) == Some{k} : Mu()}:
  opt.some(Me.Read(v, 1, i), Sk.Raw(m, 1, i), k, e, h)

def one.at(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, x: Sigma<&2, &2, U32, k => {Me.Read(v, 1, i) == Some{k} : Mu()}>, +g: W.In(w, 1, i), +r: {Sk.Raw(w, 1, i) == Sk.Raw(m, 1, i) : Mu()}, h: Sk.Mem(Sk.Late{Nil{}, m, v}, i)) -> Sk.Is(v, w, 1, i):
  (+k, +e) = x
  Equal.trans(Mu(), Me.Read(v, 1, i), Some{k}, Me.Read(w, 1, i), e, Equal.sym(Mu(), Me.Read(w, 1, i), Some{k}, K.trans3(Mu(), Me.Read(w, 1, i), Sk.Raw(w, 1, i), Sk.Raw(m, 1, i), Some{k}, Sk.in.raw(w, 1, i, g), r, reads(m, v, i, k, e, h))))

def in.more(+v: Mm.Buffers, +w: Mm.Buffers, +a: U32, +c: U32, +i: U32, +e: {W.Size(v, 1) == Some{a} : Mu()}, +f: {W.Size(w, 1) == Some{c} : Mu()}, +l: Yes(U32.is_le(a, c)), g: W.In(v, 1, i)) -> W.In(w, 1, i):
  (+n, g1) = g
  (en, +o) = g1
  +q = {K.some.inj(U32, n, a, Equal.trans(Mu(), Some{n}, W.Size(v, 1), Some{a}, Equal.sym(Mu(), W.Size(v, 1), Some{n}, en), e)) : {n == a : U32}}
  (c, (f, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, c), K.and.l(U32.is_lt(i, 1073741824), U32.is_lt(i, n), o), Q.lt.le.trans(i, a, c, (%q : Yes(U32.is_lt(i, _)); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, n), o)), l))))

# how the memory m of the model gives the words: d is its buffer, and the lane gets q pages
def W1(+v: Mm.Buffers, +d: Mm.Buffer, +q: U32) -> Mm.Buffers:
  Put(Fr.Given(v, 1, q, d), q)

def longer.go(k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +q: U32, +a: U32, +c: U32, +j: Nat, +h: L.Mems(j, Nil{}, m, v), +z: {j == U32.to_nat(1073741824) : Nat}, +e: {W.Size(v, 1) == Some{a} : Mu()}, +f: {W.Size(W1(v, d, q), 1) == Some{c} : Mu()}, +l: Yes(U32.is_le(a, c)), +em: {Mm.Buffers.at(m, 1) == Some{d} : MB()}, +bg: Lo.Big(Fr.Given(v, 1, q, d)), +o: Gc.Le(k, U32.to_nat(a))) ->
  S.Words.both(k, v, 1, 0n, W1(v, d, q), 1, 0n):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (L.longer.one(U32.is_lt(Gr.U(p), 1073741824), v, W1(v, d, q), 1, a, Gr.U(p), e, L.below(p, 1n+p, a, K.le.refl(1n+p), o), {==}, +g => one.at(m, v, W1(v, d, q), Gr.U(p), Sk.in.some(v, 1, Gr.U(p), g), in.more(v, W1(v, d, q), a, c, Gr.U(p), e, f, l, g), raw.one(m, v, d, q, Gr.U(p), em, bg), Sk.all.at(~Sk.Late, ~Sk.Mem, Sk.Late{Nil{}, m, v}, j, Gr.U(p), h, Sk.in.small(v, 1, Gr.U(p), j, g, z)))),
        longer.go(p, m, v, d, q, a, c, j, h, z, e, f, l, em, bg, K.le.trans(p, 1n+p, U32.to_nat(a), K.le.succ(p, p, K.le.refl(p)), o)))

# the words that come later are those of the model too
def late.of(x: Mu(), y: Mu(), +z: Mu(), a: Sk.Opt(Sk.Else(x, None{}), z), h: @+k: U32 -> @+e: {y == Some{k} : Mu()} -> {z == Some{k} : Mu()}) -> Sk.Opt(Sk.Else(x, Sk.Else(y, None{})), z):
  match x y:
    case Some{_} _:
      a
    case None{} Some{+k}:
      h(k)({==})
    case None{} None{}:
      Unit{}

def late.one(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, a: Sk.Mem(Sk.Late{Nil{}, m, v}, i), h: @+k: U32 -> @+e: {Me.Read(w, 1, i) == Some{k} : Mu()} -> {Sk.Raw(m, 1, i) == Some{k} : Mu()}) -> Sk.Mem(Sk.Late{Con{w, Nil{}}, m, v}, i):
  late.of(Me.Read(v, 1, i), Me.Read(w, 1, i), Sk.Raw(m, 1, i), a, h)

def late.go(j: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +q: U32, +em: {Mm.Buffers.at(m, 1) == Some{d} : MB()}, +bg: Lo.Big(Fr.Given(v, 1, q, d)), h: L.Mems(j, Nil{}, m, v)) -> L.Mems(j, Con{W1(v, d, q), Nil{}}, m, v):
  match j:
    case 0n:
      Unit{}
    case 1n++p:
      (a, b) = h
      (late.one(m, v, W1(v, d, q), Gr.U(p), a, +k => +e => Equal.trans(Mu(), Sk.Raw(m, 1, Gr.U(p)), Sk.Raw(W1(v, d, q), 1, Gr.U(p)), Some{k}, Equal.sym(Mu(), Sk.Raw(W1(v, d, q), 1, Gr.U(p)), Sk.Raw(m, 1, Gr.U(p)), raw.one(m, v, d, q, Gr.U(p), em, bg)), K.p2.fst({Sk.Raw(W1(v, d, q), 1, Gr.U(p)) == Some{k} : Mu()}, W.In(W1(v, d, q), 1, Gr.U(p)), Sk.raw.read(W1(v, d, q), 1, Gr.U(p), k, e)))), late.go(p, m, v, d, q, em, bg, b))

# and so are they when the memory stays
def same.go(j: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : MB()}, h: L.Mems(j, Nil{}, m, v)) -> L.Mems(j, Con{w, Nil{}}, m, v):
  match j:
    case 0n:
      Unit{}
    case 1n++p:
      (+a, b) = h
      (late.one(m, v, w, Gr.U(p), a, +k => +e => reads(m, v, Gr.U(p), k, Equal.trans(Mu(), Me.Read(v, 1, Gr.U(p)), Me.Read(w, 1, Gr.U(p)), Some{k}, Equal.cong(MB(), Mu(), x => W.Read.at(x, Gr.U(p)), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), e1)), e), a)), same.go(p, m, v, w, e1, b))

# LEMMA: an answer that leaves the memory shows no new word of it
def sim.same(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : MB()}, s: L.Sim(host, two, n, waits, Nil{}, m, v)) -> L.Sim(host, two, n, waits, Con{w, Nil{}}, m, v):
  (a, s1) = s
  (b, s2) = s1
  (c, f) = s2
  (ms, r) = c
  (a, (b, ((same.go(n, m, v, w, e1, ms), r), f)))

# the number of pages that the lane gets
def Gets(+most: U32, +v: Mm.Buffers, +p: U32) -> U32:
  Sv.Spirv.grown(Some{0n}, p, Sv.Spirv.control(v, 4), Md.Cap(most))

def Mine(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +p: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, w => Gc.And(Good(two, most, v, w), Gc.And(F.Pages(w, 1, Gets(most, v, p)), L.Sim(Md.Has.host(most), two, n, False{}, Con{w, Nil{}}, m, v)))>

def memory.at(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n2: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +v4: S.Control.is(v, 4, Sv.Spirv.control(v, 4)), +pv: F.Pages(v, 1, p), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +en: {n == U32.to_nat(1073741824) : Nat}, s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v),
  +d: Mm.Buffer, +em: {Mm.Buffers.at(m, 1) == Some{d} : MB()}) -> Mine(two, most, n, m, v, p):
  (+lp, +s1v) = pv
  (a, s1) = s
  (b, s2b) = s1
  (c, fx) = s2b
  (+ms, r) = c
  +q = Gets(most, v, p)
  +fa = {fair(p, Sv.Spirv.control(v, 4), Md.Cap(most), below(p, most, gv, lp)) : Fair(p, Sv.Spirv.control(v, 4), Md.Cap(most), q)}
  +l2 = {K.p2.fst(Gc.And(Yes(U32.is_le(p, q)), Yes(U32.is_le(q, Md.Cap(most)))), Gc.And(Gc.Alt({p == q : U32}, Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(Sv.Spirv.control(v, 4))), U32.to_nat(q))), Gc.Alt({q == U32.add(p, Sv.Spirv.control(v, 4)) : U32}, {U32.is_lt(U32.sub(Md.Cap(most), p), Sv.Spirv.control(v, 4)) == True{} : Bool})), fa) : Gc.And(Yes(U32.is_le(p, q)), Yes(U32.is_le(q, Md.Cap(most))))}
  +sq = {small(q, most, gv, K.p2.snd(Yes(U32.is_le(p, q)), Yes(U32.is_le(q, Md.Cap(most))), l2)) : Yes(U32.is_lt(q, 65536))}
  +g = Fr.Given(v, 1, q, d)
  +bg = {Lo.big.move(v, g, bv, Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(v, 0), Fr.given.other(d, v, 1, q, 0, {==}))) : Lo.Big(g)}
  +pw = {has.pages(v, g, q, bg, 1, {==}, q, sq, Fr.given.size(d, v, 1, q)) : F.Pages(W1(v, d, q), 1, q)}
  +lo = {(U32.mul(p, 16384), (s1v, longer.go(U32.to_nat(U32.mul(p, 16384)), m, v, d, q, U32.mul(p, 16384), U32.mul(q, 16384), n, ms, en, s1v, K.p2.snd(Yes(U32.is_lt(q, 65536)), {W.Size(W1(v, d, q), 1) == Some{U32.mul(q, 16384)} : Mu()}, pw), Fh.pages.le(p, q, lp, sq, K.p2.fst(Yes(U32.is_le(p, q)), Yes(U32.is_le(q, Md.Cap(most))), l2)), em, bg, K.le.refl(U32.to_nat(U32.mul(p, 16384)))))) : N.Longer(v, W1(v, d, q), 1)}
  (W1(v, d, q), (with.one(two, most, v, d, Sv.Spirv.control(v, 4), p, n2, q, gv, hh, f, bv, st, v3, v4, pv, s2, lo, {==}, fa), (pw, (a, (b, ((late.go(n, m, v, d, q, em, bg, ms), r), fx))))))

def memory.of(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +p: U32, +n2: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +v4: S.Control.is(v, 4, Sv.Spirv.control(v, 4)), +pv: F.Pages(v, 1, p), +s2: {W.Size(v, 2) == Some{n2} : Mu()}, +en: {n == U32.to_nat(1073741824) : Nat}, s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v),
  +pm: U32, d: Fr.There(m, 1, pm)) -> Mine(two, most, n, m, v, p):
  (+d0, d1) = d
  (em, _) = d1
  memory.at(two, most, n, m, v, p, n2, gv, hh, f, bv, st, v3, v4, pv, s2, en, s, d0, em)

# LEMMA: the program asked for pages of the memory. pm: how many the model has
def memory(+two: Nat, +most: U32, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +p: U32, +gv: {Md.Gives(most) == True{} : Bool}, +hh: {Md.Has.host(most) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), Size(two)) == True{} : Bool}, +bv: Lo.Big(v), +st: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, 1), +v4: S.Control.is(v, 4, Sv.Spirv.control(v, 4)), +pv: F.Pages(v, 1, p), +en: {n == U32.to_nat(1073741824) : Nat}, +s: L.Sim(Md.Has.host(most), two, n, False{}, Nil{}, m, v), pg: F.Paged.at(True{}, v), pm: Sigma<&2, &2, U32, p => F.Pages(m, 1, p)>) -> Mine(two, most, n, m, v, p):
  (_, pg2) = pg
  (+p2, pa) = pg2
  (_, s2) = pa
  (+pm0, pb) = pm
  memory.of(two, most, n, m, v, p, U32.mul(p2, 16384), gv, hh, f, bv, st, v3, v4, pv, s2, en, s, pm0, Fr.there(m, 1, pm0, pb))
