import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_bar.bend as Dr
import ./lanes_done_asks.bend as Da
import ./lanes_echo_touched.bend as Et

# A turn on the way and the same turn of the real lane: the bond stays
# ====================================================================
#
# For Done.law. m and u are the buffers on the way and those of the lane, and Bond of ./lanes_done_near.bend holds. The turn makes m2 of the one and u2 of the other, and ./lanes_done_asks.bend says how these are alike. LEMMA bond: behind the turn the bond holds again.
# The likeness leaves some words free. Such a word of m2 and u2 is the same for another reason: it was so before the turn, or neither turn wrote it.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Size(+a: Mm.Buffers, +c: Mm.Buffers, +b: U32) -> Data:
  {W.Size(c, b) == W.Size(a, b) : Mu()}

# One word
# --------

def in.move(+a: Mm.Buffers, +c: Mm.Buffers, +b: U32, +i: U32, +s: Size(a, c, b), h: W.In(c, b, i)) -> W.In(a, b, i):
  (%s : Sigma<&2, &2, U32, n => K.P2({_ == Some{n} : Mu()}, {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, n)) == True{} : Bool})>; h)

def some.in(+a: Mm.Buffers, +b: U32, +i: U32, +y: U32, +e: {Me.Read(a, b, i) == Some{y} : Mu()}) -> W.In(a, b, i):
  K.p2.snd({Sa.Raw(a, b, i) == Some{y} : Mu()}, W.In(a, b, i), Sa.raw.read(a, b, i, y, e))

# a word that is not there is not there in buffers of the same size
def none.no(+y: U32, +a: Mm.Buffers, +b: U32, +i: U32, +n: {Me.Read(a, b, i) == None{} : Mu()}, h: Sigma<&2, &2, U32, z => {Me.Read(a, b, i) == Some{z} : Mu()}>) -> {Some{y} == None{} : Mu()}:
  (+z, e) = h
  K.none.some(U32, {Some{y} == None{} : Mu()}, z, Equal.trans(Mu(), None{}, Me.Read(a, b, i), Some{z}, Equal.sym(Mu(), Me.Read(a, b, i), None{}, n), e))

def none.at(x: Mu(), +a: Mm.Buffers, +c: Mm.Buffers, +b: U32, +i: U32, +s: Size(a, c, b), +n: {Me.Read(a, b, i) == None{} : Mu()}, +ex: {Me.Read(c, b, i) == x : Mu()}) -> {x == None{} : Mu()}:
  match x:
    case None{}:
      {==}
    case Some{+y}:
      none.no(y, a, b, i, n, Sa.in.some(a, b, i, in.move(a, c, b, i, s, some.in(c, b, i, y, ex))))

def none(+a: Mm.Buffers, +c: Mm.Buffers, +b: U32, +i: U32, +s: Size(a, c, b), +n: {Me.Read(a, b, i) == None{} : Mu()}) -> {Me.Read(c, b, i) == None{} : Mu()}:
  none.at(Me.Read(c, b, i), a, c, b, i, s, n, {==})

def Same(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(m, b, i) == Me.Read(u, b, i) : Mu()}

# LEMMA: a word that is not free is the same behind the turn
def word.at(x: Mu(), +f: Dl.Free, +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +l: Dl.Likes(f, m2, u2), +lo: Sa.Four.is(b), +sm: Size(m, m2, b), +su: Size(u, u2, b), +nf: Yes(Bool.not(Dl.Is.free(f, b, i))), +e: Same(m, u, b, i), +ex: {Me.Read(m2, b, i) == x : Mu()}) -> Same(m2, u2, b, i):
  match x:
    case Some{+y}:
      Equal.trans(Mu(), Me.Read(m2, b, i), Some{y}, Me.Read(u2, b, i), ex, Equal.sym(Mu(), Me.Read(u2, b, i), Some{y}, Dl.read(f, m2, u2, b, i, y, l, lo, nf, ex)))
    case None{}:
      +n0 = {none(m2, m, b, i, Equal.sym(Mu(), W.Size(m2, b), W.Size(m, b), sm), ex) : {Me.Read(m, b, i) == None{} : Mu()}}
      Equal.trans(Mu(), Me.Read(m2, b, i), None{}, Me.Read(u2, b, i), ex, Equal.sym(Mu(), Me.Read(u2, b, i), None{}, none(u, u2, b, i, su, (%e : {_ == None{} : Mu()}; n0))))

def word(+f: Dl.Free, +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +l: Dl.Likes(f, m2, u2), +lo: Sa.Four.is(b), +sm: Size(m, m2, b), +su: Size(u, u2, b), +nf: Yes(Bool.not(Dl.Is.free(f, b, i))), +e: Same(m, u, b, i)) -> Same(m2, u2, b, i):
  word.at(Me.Read(m2, b, i), f, b, i, m, u, m2, u2, l, lo, sm, su, nf, e, {==})

# Some words
# ----------

def Opens(n: Nat, +f: Dl.Free, +b: U32, +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Yes(Bool.not(Dl.Is.free(f, b, Gr.U(Nat.add(a, p))))), Opens(p, f, b, a))

def words(n: Nat, +f: Dl.Free, +b: U32, +a: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +l: Dl.Likes(f, m2, u2), +lo: Sa.Four.is(b), +sm: Size(m, m2, b), +su: Size(u, u2, b), o: Opens(n, f, b, a), w: S.Words.both(n, m, b, a, u, b, a)) -> S.Words.both(n, m2, b, a, u2, b, a):
  match n o w:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{o1, o2} Tuple{w1, w2}:
      (word(f, b, Gr.U(Nat.add(a, p)), m, u, m2, u2, l, lo, sm, su, o1, w1), words(p, f, b, a, m, u, m2, u2, l, lo, sm, su, o2, w2))

# The memory has no free word
# ---------------------------

def opens.memory(n: Nat, +f: Dl.Free, +a: Nat) -> Opens(n, f, 1, a):
  match n f:
    case 0n _:
      Unit{}
    case 1n++p Dl.Free{+k, +t, +e, +w}:
      ({==}, opens.memory(p, Dl.Free{k, t, e, w}, a))

def longer(+f: Dl.Free, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +l: Dl.Likes(f, m2, u2), +sm: Size(m, m2, 1), +su: Size(u, u2, 1), h: N.Longer(m, u, 1)) -> N.Longer(m2, u2, 1):
  (+n, (+e, w)) = h
  (n, (Equal.trans(Mu(), W.Size(m2, 1), W.Size(m, 1), Some{n}, sm, e), words(U32.to_nat(n), f, 1, 0n, m, u, m2, u2, l, Inr{Inl{{==}}}, sm, su, opens.memory(U32.to_nat(n), f, 0n), w)))

# The words of control
# --------------------

# the span is one of ps
def Has(ps: Ck.Spans(), +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Ck.Span{+c, +k}, rest}:
      Gc.Alt(Gc.And({c == a : Nat}, {k == n : Nat}), Has(rest, a, n))

def has.in(ps: Ck.Spans(), +a: Nat, +n: Nat, +x: Nat, h: Has(ps, a, n), +le: Yes(Nat.is_le(a, x)), +lt: Yes(Nat.is_lt(x, Nat.add(n, a)))) -> Yes(Ck.In(ps, x)):
  match ps h:
    case Nil{} h0:
      Empty.absurd(Yes(Ck.In(Nil{}, x)), h0)
    case Con{Ck.Span{+c, +k}, +rest} Inl{Tuple{+p, +q}}:
      Dr.here(c, k, rest, x, (%Equal.sym(Nat, c, a, p) : Yes(Nat.is_le(_, x)); le), (%Equal.sym(Nat, c, a, p) : Yes(Nat.is_lt(x, Nat.add(k, _))); (%Equal.sym(Nat, k, n, q) : Yes(Nat.is_lt(x, Nat.add(_, a))); lt)))
    case Con{Ck.Span{+c, +k}, +rest} Inr{r}:
      Dr.later(c, k, rest, x, has.in(rest, a, n, x, r, le, lt))

def Fits(+two: Nat) -> Data:
  Yes(Nm.fits(Nu.n32(), Nat.add(Sl.Slice.links(two), 100n)))

def Own(+two: Nat) -> Ck.Spans():
  Dr.Own(Sl.Slice.links(two))

def open(+two: Nat, +t: Bool, +e: Bool, +w: Bool, +x: Nat, +fx: Yes(Nm.fits(Nu.n32(), x)), h: Yes(Ck.In(Own(two), x))) -> Yes(Bool.not(Dl.Is.free(Dr.Fr(two, t, e, w), 0, Gr.U(x)))):
  +links = Sl.Slice.links(two)
  +r0 = {Own(two) : Ck.Spans()}
  +r1 = {Dl.When(Bool.not(e), 38n, 1n, r0) : Ck.Spans()}
  +r2 = {Dl.When(Bool.not(t), 34n, 1n, r1) : Ck.Spans()}
  %Equal.sym(Nat, U32.to_nat(Gr.U(x)), x, Et.number(x, fx)) : Yes(Bool.not(Bool.not(Ck.In(Dl.Control.kept(links, t, e, w), _))))
  Dr.kept.not(Ck.In(Dl.Control.kept(links, t, e, w), x), Dr.when.skip(w, 4n, 2n, r2, x, Dr.when.skip(Bool.not(t), 34n, 1n, r1, x, Dr.when.skip(Bool.not(e), 38n, 1n, r0, x, h))))

# the words of one span of Own
def opens.span(n: Nat, +two: Nat, +t: Bool, +e: Bool, +w: Bool, +a: Nat, +c: Nat, +f: Fits(two), +le: Yes(Nat.is_le(n, c)), +top: Yes(Nat.is_le(Nat.add(a, c), Nat.add(Sl.Slice.links(two), 100n))), +h: Has(Own(two), a, c)) -> Opens(n, Dr.Fr(two, t, e, w), 0, a):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +lt = {(%K.add.comm(a, c) : Yes(Nat.is_lt(Nat.add(a, p), _)); K.le.lt(Nat.add(a, p), Nat.add(a, c), (%K.add.succ(a, p) : Yes(Nat.is_le(_, Nat.add(a, c))); K.le.mono(a, 1n+p, c, le)))) : Yes(Nat.is_lt(Nat.add(a, p), Nat.add(c, a)))}
      +lq = {K.le.trans(Nat.add(a, p), Nat.add(a, c), Nat.add(Sl.Slice.links(two), 100n), K.le.mono(a, p, c, K.le.trans(p, 1n+p, c, K.le.succ(p, p, K.le.refl(p)), le)), top) : Yes(Nat.is_le(Nat.add(a, p), Nat.add(Sl.Slice.links(two), 100n)))}
      (open(two, t, e, w, Nat.add(a, p), Nm.fits.le(Nu.n32(), Nat.add(a, p), Nat.add(Sl.Slice.links(two), 100n), lq, f), has.in(Own(two), a, c, Nat.add(a, p), h, K.le.add(a, p), lt)), opens.span(p, two, t, e, w, a, c, f, K.le.trans(p, 1n+p, c, K.le.succ(p, p, K.le.refl(p)), le), top, h))

# the spans that are never free
def own(+two: Nat, +t: Bool, +e: Bool, +w: Bool, +f: Fits(two), +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +l: Dl.Likes(Dr.Fr(two, t, e, w), m2, u2), +sm: Size(m, m2, 0), +su: Size(u, u2, 0), h: Ne.Alls(Own(two), m, u)) -> Ne.Alls(Own(two), m2, u2):
  (a0, (a1, (a2, (a3, (a4, (a5, _)))))) = h
  +k = {Sl.Slice.links(two) : Nat}
  +g = {Dr.Fr(two, t, e, w) : Dl.Free}
  +k0 = {Inl{{==}} : Sa.Four.is(0)}
  +r = {Nat.sub(k, 50n) : Nat}
  +s4 = {(%Equal.sym(Nat, Nat.add(50n, r), k, K.le.sub(50n, k, {==})) : Yes(Nat.is_le(_, Nat.add(k, 100n))); K.le.add(k, 100n)) : Yes(Nat.is_le(Nat.add(50n, r), Nat.add(k, 100n)))}
  +s5 = {(%Equal.sym(Nat, Nat.add(Nat.add(k, 96n), 4n), Nat.add(k, 100n), K.add.assoc(k, 96n, 4n)) : Yes(Nat.is_le(_, Nat.add(k, 100n))); K.le.refl(Nat.add(k, 100n))) : Yes(Nat.is_le(Nat.add(Nat.add(k, 96n), 4n), Nat.add(k, 100n)))}
  (words(1n, g, 0, 0n, m, u, m2, u2, l, k0, sm, su, opens.span(1n, two, t, e, w, 0n, 1n, f, {==}, {==}, Inl{({==}, {==})}), a0),
    (words(18n, g, 0, 16n, m, u, m2, u2, l, k0, sm, su, opens.span(18n, two, t, e, w, 16n, 18n, f, {==}, {==}, Inr{Inl{({==}, {==})}}), a1),
      (words(3n, g, 0, 35n, m, u, m2, u2, l, k0, sm, su, opens.span(3n, two, t, e, w, 35n, 3n, f, {==}, {==}, Inr{Inr{Inl{({==}, {==})}}}), a2),
        (words(7n, g, 0, 39n, m, u, m2, u2, l, k0, sm, su, opens.span(7n, two, t, e, w, 39n, 7n, f, {==}, {==}, Inr{Inr{Inr{Inl{({==}, {==})}}}}), a3),
          (words(r, g, 0, 50n, m, u, m2, u2, l, k0, sm, su, opens.span(r, two, t, e, w, 50n, r, f, K.le.refl(r), s4, Inr{Inr{Inr{Inr{Inl{({==}, {==})}}}}}), a4),
            (words(4n, g, 0, Nat.add(k, 96n), m, u, m2, u2, l, k0, sm, su, opens.span(4n, two, t, e, w, Nat.add(k, 96n), 4n, f, {==}, s5, Inr{Inr{Inr{Inr{Inr{Inl{({==}, {==})}}}}}}), a5), Unit{}))))))

# The likeness in front of the turn
# ---------------------------------

# a count is free, or it is the same
def Keeps(+c: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  Gc.Alt({c == True{} : Bool}, Ne.Eqs(m, u, i))

def with.one(c: Bool, +i: U32, +rest: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers, k: Keeps(c, m, u, i), a: Ne.Alls(rest, m, u)) -> Ne.Alls(Dl.When(Bool.not(c), U32.to_nat(i), 1n, rest), m, u):
  match c k:
    case True{} _:
      a
    case False{} Inl{x}:
      K.ft(Ne.Alls(Dl.When(True{}, U32.to_nat(i), 1n, rest), m, u), Equal.sym(Bool, False{}, True{}, x))
    case False{} Inr{x}:
      (Ne.one(m, u, i, x), a)

def with.counts(last: Bool, +two: Nat, +t: Bool, +e: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +k34: Keeps(t, m, u, 34), +k38: Keeps(e, m, u, 38), h: Ne.Alls(Ne.Kept(two, last), m, u)) -> Ne.Alls(Dl.Control.kept(Sl.Slice.links(two), t, e, last), m, u):
  match last h:
    case False{} +h0:
      with.one(t, 34, Dl.When(Bool.not(e), 38n, 1n, Own(two)), m, u, k34, with.one(e, 38, Own(two), m, u, k38, h0))
    case True{} Tuple{w, +h0}:
      (w, with.one(t, 34, Dl.When(Bool.not(e), 38n, 1n, Own(two)), m, u, k34, with.one(e, 38, Own(two), m, u, k38, h0)))

# LEMMA: the bond is a likeness with the free words of the turn
def likes(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +t: Bool, +e: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +k34: Keeps(t, m, u, 34), +k38: Keeps(e, m, u, 38), h: Ne.Bond(two, b, keep, last, m, u)) -> Dl.Likes(Dr.Fr(two, t, e, last), m, u):
  (((a, _), (((w, (w2, w3)), _), (_, (_, (top, _)))))) = h
  (U32.to_nat(1073741824), ({==}, (Ne.control(Sl.Slice.links(two), t, e, last, m, u, with.counts(last, two, t, e, m, u, k34, k38, a), top, U32.to_nat(1073741824)), (Ne.memory(U32.to_nat(1073741824), Dr.Fr(two, t, e, last), m, u, w), (w2, w3)))))

# The counts behind the turn
# --------------------------

def less.move(+a: Mm.Buffers, +c: Mm.Buffers, +s: Size(a, c, 1), +e: {Me.Read(a, 0, 34) == Me.Read(c, 0, 34) : Mu()}, h: Ne.Less(a)) -> Ne.Less(c):
  (x, (p, (g, ((l, z), lt)))) = h
  (x, (p, ((%e : {_ == Some{x} : Mu()}; g), ((l, Equal.trans(Mu(), W.Size(c, 1), W.Size(a, 1), Some{U32.mul(p, 16384)}, s, z)), lt))))

def said(+m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +sm: Size(m, m2, 1), +su: Size(u, u2, 1), o: Da.Old(u, m, m2, u2, 34), h: Ne.Memory.said(m, u)) -> Ne.Memory.said(m2, u2):
  match o h:
    case Inl{e} _:
      Inl{e}
    case Inr{Tuple{+eu, +em}} Inl{x}:
      Inl{K.trans3(Mu(), Me.Read(m2, 0, 34), Me.Read(m, 0, 34), Me.Read(u, 0, 34), Me.Read(u2, 0, 34), em, x, Equal.sym(Mu(), Me.Read(u2, 0, 34), Me.Read(u, 0, 34), eu))}
    case Inr{Tuple{+eu, +em}} Inr{Inl{x}}:
      Inr{Inl{Ne.all.move(u, u2, 34, 1, su, Equal.sym(Mu(), Me.Read(u2, 0, 34), Me.Read(u, 0, 34), eu), x)}}
    case Inr{Tuple{+eu, +em}} Inr{Inr{Tuple{x, y}}}:
      Inr{Inr{(less.move(m, m2, sm, Equal.sym(Mu(), Me.Read(m2, 0, 34), Me.Read(m, 0, 34), em), x), Ne.told.move(u, u2, su, Equal.sym(Mu(), Me.Read(u2, 0, 34), Me.Read(u, 0, 34), eu), y))}}

def near(+m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +su: Size(u, u2, 2), o: Da.Old(u, m, m2, u2, 38), h: B.Pages.near(m, u, 38, 2)) -> B.Pages.near(m2, u2, 38, 2):
  match o h:
    case Inl{e} _:
      Inl{e}
    case Inr{Tuple{+eu, +em}} Inl{x}:
      Inl{K.trans3(Mu(), Me.Read(m2, 0, 38), Me.Read(m, 0, 38), Me.Read(u, 0, 38), Me.Read(u2, 0, 38), em, x, Equal.sym(Mu(), Me.Read(u2, 0, 38), Me.Read(u, 0, 38), eu))}
    case Inr{Tuple{+eu, +em}} Inr{x}:
      Inr{Ne.all.move(u, u2, 38, 2, su, Equal.sym(Mu(), Me.Read(u2, 0, 38), Me.Read(u, 0, 38), eu), x)}

# The words of a question
# -----------------------

def Keep(+q: U32) -> Bool:
  Bool.not(U32.is_eq(q, 0))

def asked(+q: U32, +m2: Mm.Buffers, +u2: Mm.Buffers, +eq: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool}, a: Da.Asked(Me.Read(m2, 0, 0), m2, u2)) -> Ne.Asked(Keep(q), m2, u2):
  match a:
    case Inl{Inl{e}}:
      Inl{(%Equal.sym(U32, q, 0, K.some.inj(U32, q, 0, Equal.trans(Mu(), Some{q}, Me.Read(m2, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(m2, 0, 0), Some{q}, eq), e))) : {Keep(_) == False{} : Bool}; {==})}
    case Inl{Inr{e}}:
      K.ft(Ne.Asked(Keep(q), m2, u2), (%K.some.inj(U32, q, 6, Equal.trans(Mu(), Some{q}, Me.Read(m2, 0, 0), Some{6}, Equal.sym(Mu(), Me.Read(m2, 0, 0), Some{q}, eq), e)) : {U32.is_eq(_, 6) == False{} : Bool}; n6))
    case Inr{Tuple{x, y}}:
      Inr{(y, (x, Unit{}))}

# What holds for the lane alone
# -----------------------------

def top(+links: Nat, +u: Mm.Buffers, +u2: Mm.Buffers, +su: Size(u, u2, 0), h: Ne.Top(links, u)) -> Ne.Top(links, u2):
  (+j, (+ej, (+y, +ey))) = h
  (j, (ej, Sa.in.some(u2, 0, j, in.move(u2, u, 0, j, Equal.sym(Mu(), W.Size(u2, 0), W.Size(u, 0), su), some.in(u, 0, j, y, ey)))))

def Mode(+two: Nat, +u: Mm.Buffers, +u2: Mm.Buffers) -> Data:
  {S.Link(u, two, G.At.mode()) == S.Link(u2, two, G.At.mode()) : Mu()}

# the spare word of the way is there, and the turn on the way leaves it
def Spares(+b: U32, +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(W.In(m, 1, Ne.Spare(b)), {Me.Read(m2, 1, Ne.Spare(b)) == Me.Read(m, 1, Ne.Spare(b)) : Mu()})

def capped(+two: Nat, +b: U32, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +sm: Size(m, m2, 1), +w: N.Longer(m, u, 1), +w2: N.Longer(m2, u2, 1), +e: Mode(two, u, u2), s: Spares(b, m, m2), h: Ne.Capped(two, b, u)) -> Ne.Capped(two, b, u2):
  (+i, +k) = s
  (+o, (+a, +c)) = h
  +j = {Ne.Spare(b) : U32}
  +i2 = {in.move(m2, m, 1, j, Equal.sym(Mu(), W.Size(m2, 1), W.Size(m, 1), sm), i) : W.In(m2, 1, j)}
  (o, ((%e : {_ == Some{o} : Mu()}; a), Equal.trans(Mu(), Me.Read(u2, 1, j), Me.Read(m2, 1, j), Some{U32.from_nat(Se.Cap.of(o))}, Equal.sym(Mu(), Me.Read(m2, 1, j), Me.Read(u2, 1, j), Ne.longer.at(m2, u2, j, w2, i2)),
    K.trans3(Mu(), Me.Read(m2, 1, j), Me.Read(m, 1, j), Me.Read(u, 1, j), Some{U32.from_nat(Se.Cap.of(o))}, k, Ne.longer.at(m, u, j, w, i), c))))

# The bond behind the turn
# ------------------------

# the sizes of the four buffers
def Sizes(+a: Mm.Buffers, +c: Mm.Buffers) -> Data:
  K.P2(Size(a, c, 0), K.P2(Size(a, c, 1), Size(a, c, 2)))

def size.chain(+m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +sm: Size(m, m2, 1), +su: Size(u, u2, 1), +s: B.Same.size(m, u, 1)) -> B.Same.size(m2, u2, 1):
  K.trans3(Mu(), W.Size(u2, 1), W.Size(u, 1), W.Size(m, 1), W.Size(m2, 1), su, s, Equal.sym(Mu(), W.Size(m2, 1), W.Size(m, 1), sm))

def own.of(last: Bool, +two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Alls(Ne.Kept(two, last), m, u)) -> Ne.Alls(Own(two), m, u):
  match last h:
    case False{} h0:
      h0
    case True{} Tuple{_, h0}:
      h0

def wholes(+f: Dl.Free, +m: Mm.Buffers, +u: Mm.Buffers, h: Dl.Likes(f, m, u)) -> Gc.And(Dl.Whole(m, u, 2), Dl.Whole(m, u, 3)):
  (_, (_, (_, (_, x)))) = h
  x

# LEMMA. q is the status of the turn, and it is not 6
def bond(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +t: Bool, +e: Bool, +q: U32, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +f: Fits(two), +zm: Sizes(m, m2), +zu: Sizes(u, u2), +l: Dl.Likes(Dr.Fr(two, t, e, last), m2, u2), +as: Da.Asked(Me.Read(m2, 0, 0), m2, u2), +ol: Da.Olds(u, m, m2, u2), +eq: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool}, +eb: S.Control.is(u2, G.Reg.base(), b), +md: Mode(two, u, u2), +sp: Spares(b, m, m2), h: Ne.Bond(two, b, keep, last, m, u)) -> Ne.Bond(two, b, Keep(q), False{}, m2, u2):
  (sm0, (+sm1, sm2)) = zm
  (+su0, (+su1, su2)) = zu
  (o34, o38) = ol
  (((a, (c1, c2)), (((+w, _), s), (_, (_, (tp, (cp, _))))))) = h
  +w2 = {longer(Dr.Fr(two, t, e, last), m, u, m2, u2, l, sm1, su1, w) : N.Longer(m2, u2, 1)}
  (((own(two, t, e, last, f, m, u, m2, u2, l, sm0, su0, own.of(last, two, m, u, a)), (said(m, u, m2, u2, sm1, su1, o34, c1), near(m, u, m2, u2, su2, o38, c2))),
    (((w2, wholes(Dr.Fr(two, t, e, last), m2, u2, l)), size.chain(m, u, m2, u2, sm1, su1, s)),
      (asked(q, m2, u2, eq, n6, as), (eb, (top(Sl.Slice.links(two), u, u2, su0, tp), (capped(two, b, m, u, m2, u2, sm1, w, w2, md, sp, cp), Inl{{==}})))))))
