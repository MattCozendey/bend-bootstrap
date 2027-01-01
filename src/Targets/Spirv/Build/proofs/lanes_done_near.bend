import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ng
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_done_like.bend as Dl
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

# From the end of a dispatch to the start of the next one
# =======================================================
#
# For Done.law. Near of ./lanes_solo.bend says how the next dispatch finds the buffers. LEMMA likes: that is a Likes of ./lanes_done_like.bend, with the words free that the end and the start of a dispatch write

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# Control
# -------

# the words of the spans are the same in both
def Alls(ps: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Ck.Span{+a, +n}, rest}:
      Gc.And(S.Words.both(n, m, 0, a, u, 0, a), Alls(rest, m, u))

def Eqs(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(m, 0, i) == Me.Read(u, 0, i) : Mu()}

def span.at(+a: Nat, +n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +h: Yes(Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(n, a))), w: S.Words.both(n, m, 0, a, u, 0, a)) -> Eqs(m, u, i):
  +le = {K.and.l(Nat.is_le(a, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), Nat.add(n, a)), h) : Yes(Nat.is_le(a, U32.to_nat(i)))}
  +lt = {K.and.r(Nat.is_le(a, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), Nat.add(n, a)), h) : Yes(Nat.is_lt(U32.to_nat(i), Nat.add(n, a)))}
  %Ar.as.nat(i) : Eqs(m, u, _)
  %K.le.sub(a, U32.to_nat(i), le) : Eqs(m, u, Gr.U(_))
  Bh.both.at(n, Nat.sub(U32.to_nat(i), a), m, 0, a, u, Ng.sub.lt(a, U32.to_nat(i), n, le, (%K.add.comm(n, a) : Yes(Nat.is_lt(U32.to_nat(i), _)); lt)), w)

def alls.if(b: Bool, +a: Nat, +n: Nat, +rest: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +eb: {(Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(n, a))) == b : Bool}, e: Yes(b || Ck.In(rest, U32.to_nat(i))), w: S.Words.both(n, m, 0, a, u, 0, a), k: Yes(Ck.In(rest, U32.to_nat(i))) -> Eqs(m, u, i)) -> Eqs(m, u, i):
  match b:
    case True{}:
      span.at(a, n, m, u, i, eb, w)
    case False{}:
      k(e)

def alls.at(ps: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +e: Yes(Ck.In(ps, U32.to_nat(i))), h: Alls(ps, m, u)) -> Eqs(m, u, i):
  match ps e h:
    case Nil{} e0 _:
      K.ff(Eqs(m, u, i), e0)
    case Con{Ck.Span{+a, +n}, +rest} +e0 Tuple{w, +more}:
      alls.if(Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(n, a)), a, n, rest, m, u, i, {==}, e0, w, e1 => alls.at(rest, m, u, i, e1, more))

# One word, free or not
# ---------------------

def Some.at(+u: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Sigma<&2, &2, U32, z => {Me.Read(u, b, i) == Some{z} : Mu()}>

def same.free(x: Mu(), +y: Mu(), +past: Bool, h: Sa.Alt(Yes(past), Sigma<&2, &2, U32, z => {y == Some{z} : Mu()}>)) -> Dl.Same(x, y, True{}, past):
  match x:
    case None{}:
      Unit{}
    case Some{_}:
      Inr{({==}, h)}

def same.eq(+x: Mu(), +y: Mu(), +free: Bool, +past: Bool, +e: {x == y : Mu()}) -> Dl.Same(x, y, free, past):
  %e : Dl.Same(x, _, free, past)
  Dl.same.refl(x, free, past)

def down(+i: U32, +j: U32, +n: U32, +le: Yes(Nat.is_le(U32.to_nat(i), U32.to_nat(j))), +l: Yes(U32.is_lt(j, n))) -> Yes(U32.is_lt(i, n)):
  %Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), Ng.lt.to(i, n)) : Yes(_)
  K.le.lt.lt(U32.to_nat(i), U32.to_nat(j), U32.to_nat(n), le, (%Ng.lt.to(j, n) : Yes(_); l))

def less.of(+u: Mm.Buffers, +b: U32, +i: U32, +j: U32, +le: Yes(Nat.is_le(U32.to_nat(i), U32.to_nat(j))), h: W.In(u, b, j)) -> Some.at(u, b, i):
  (+n, g) = h
  (s, +l) = g
  Sa.in.some(u, b, i, (n, (s, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), down(i, j, 1073741824, le, K.and.l(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l)), down(i, j, n, le, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l))))))

# a word before one that is there
def less(+u: Mm.Buffers, +b: U32, +i: U32, +j: U32, +le: Yes(Nat.is_le(U32.to_nat(i), U32.to_nat(j))), h: Some.at(u, b, j)) -> Some.at(u, b, i):
  (+y, e) = h
  less.of(u, b, i, j, le, K.p2.snd({Sa.Raw(u, b, j) == Some{y} : Mu()}, W.In(u, b, j), Sa.raw.read(u, b, j, y, e)))

# the last word of the machine is there
def Top(+links: Nat, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, j => K.P2({links == 1n+U32.to_nat(j) : Nat}, Some.at(v, 0, j))>

def not.le(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == False{} : Bool}) -> Yes(Nat.is_le(b, a)):
  match a b h:
    case +p 0n _:
      K.le.of_zero(p)
    case 0n 1n+(+q) e:
      K.ft(Yes(Nat.is_le(1n+q, 0n)), Equal.trans(Bool, True{}, Nat.is_le(1n, 1n+q), False{}, Equal.sym(Bool, Nat.is_le(0n, q), True{}, K.le.of_zero(q)), e))
    case 1n+p 1n+q e:
      not.le(p, q, e)

def under.of(past: Bool, +links: Nat, +i: U32, +j: U32, +u: Mm.Buffers, +e: {Nat.is_le(links, U32.to_nat(i)) == past : Bool}, +ej: {links == 1n+U32.to_nat(j) : Nat}, g: Some.at(u, 0, j)) -> Sa.Alt(Yes(past), Some.at(u, 0, i)):
  match past:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{less(u, 0, i, j, not.le(U32.to_nat(j), U32.to_nat(i), (%ej : {Nat.is_le(_, U32.to_nat(i)) == False{} : Bool}; e)), g)}

def under(+past: Bool, +links: Nat, +i: U32, +u: Mm.Buffers, +e: {Nat.is_le(links, U32.to_nat(i)) == past : Bool}, t: Top(links, u)) -> Sa.Alt(Yes(past), Some.at(u, 0, i)):
  (+j, t1) = t
  (+ej, g) = t1
  under.of(past, links, i, j, u, e, ej, g)

# LEMMA: a word of control
def control.if(b: Bool, +links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +eb: {Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(i)) == b : Bool}, h: Alls(Dl.Control.kept(links, thirty, eight, waits), m, u), t: Top(links, u)) ->
  Dl.Same(Me.Read(m, 0, i), Me.Read(u, 0, i), Dl.Control.free(i, links, thirty, eight, waits), Nat.is_le(links, U32.to_nat(i))):
  match b:
    case True{}:
      same.eq(Me.Read(m, 0, i), Me.Read(u, 0, i), Dl.Control.free(i, links, thirty, eight, waits), Nat.is_le(links, U32.to_nat(i)), alls.at(Dl.Control.kept(links, thirty, eight, waits), m, u, i, eb, h))
    case False{}:
      %Equal.sym(Bool, Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(i)), False{}, eb) : Dl.Same(Me.Read(m, 0, i), Me.Read(u, 0, i), Bool.not(_), Nat.is_le(links, U32.to_nat(i)))
      same.free(Me.Read(m, 0, i), Me.Read(u, 0, i), Nat.is_le(links, U32.to_nat(i)), under(Nat.is_le(links, U32.to_nat(i)), links, i, u, {==}, t))

def control(+links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +h: Alls(Dl.Control.kept(links, thirty, eight, waits), m, u), +t: Top(links, u), n: Nat) -> Dl.Each(n, Dl.Free{links, thirty, eight, waits}, m, u, 0):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (control.if(Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(Gr.U(p))), links, thirty, eight, waits, m, u, Gr.U(p), {==}, h, t), control(links, thirty, eight, waits, m, u, h, t, p))

# The memory
# ----------

# the spare word, for the base b of the first lane
def Spare(+b: U32) -> U32:
  U32.sub(U32.shrn(b, 2n), 2)

# the spare word is the number for the mode of now
def Capped(+two: Nat, +b: U32, +v: Mm.Buffers) -> Data:
  B.Spare.most(two, v, Me.Read(v, 1, Spare(b)))

def Mem(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(m, 1, i) == Me.Read(u, 1, i) : Mu()}

def cap.one(+x: Mu(), +y: Mu(), +o: U32, +q: U32, e: {Some{o} == Some{q} : Mu()}, h: {x == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}, k: {y == Some{U32.from_nat(Se.Cap.of(q))} : Mu()}) -> {x == y : Mu()}:
  Equal.trans(Mu(), x, Some{U32.from_nat(Se.Cap.of(o))}, y, h, Equal.sym(Mu(), y, Some{U32.from_nat(Se.Cap.of(o))}, (%Equal.sym(U32, o, q, K.some.inj(U32, o, q, e)) : {y == Some{U32.from_nat(Se.Cap.of(_))} : Mu()}; k)))

def cap.same(+two: Nat, +m: Mm.Buffers, +x: Mu(), +y: Mu(), h: B.Spare.most(two, m, x), k: B.Spare.most(two, m, y)) -> {x == y : Mu()}:
  (+o, (+e, a)) = h
  (+q, (+f, b)) = k
  cap.one(x, y, o, q, Equal.trans(Mu(), Some{o}, Me.Read(m, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode())), Some{q}, Equal.sym(Mu(), Me.Read(m, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode())), Some{o}, e), f), a, b)

def cell.spare(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +eb: S.Control.is(m, G.Reg.base(), b), +cp: Capped(two, b, m), h: B.Spare.is(m, i), g: B.Spare.most(two, m, Me.Read(u, 1, i))) -> Mem(m, u, i):
  (+c, h1) = h
  (+ec, e) = h1
  +ei = {(%K.some.inj(U32, c, b, Equal.trans(Mu(), Some{c}, Me.Read(m, 0, G.Reg.base()), Some{b}, Equal.sym(Mu(), Me.Read(m, 0, G.Reg.base()), Some{c}, ec), eb)) : {i == U32.sub(U32.shrn(_, 2n), 2) : U32}; e) : {i == Spare(b) : U32}}
  cap.same(two, m, Me.Read(m, 1, i), Me.Read(u, 1, i), (%Equal.sym(U32, i, Spare(b), ei) : B.Spare.most(two, m, Me.Read(m, 1, _)); cp), g)

# the word i of the memory
def cell.of(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +eb: S.Control.is(m, G.Reg.base(), b), +cp: Capped(two, b, m), h: Gc.Alt(Mem(m, u, i), Gc.And(B.Spare.is(m, i), B.Spare.most(two, m, Me.Read(u, 1, i))))) -> Mem(m, u, i):
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{s, e}}:
      cell.spare(two, m, u, b, i, eb, cp, s, e)

def longer.go(n: Nat, +two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(m, G.Reg.base(), b), +cp: Capped(two, b, m), w: B.Memory.words(n, two, m, u)) -> S.Words.both(n, m, 1, 0n, u, 1, 0n):
  match n w:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, rest}:
      (cell.of(two, m, u, b, Gr.U(p), eb, cp, x), longer.go(p, two, m, u, b, eb, cp, rest))

def words.same(n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(m, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}) -> S.Words.both(n, m, b, 0n, u, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%e : {Me.Read(m, b, Gr.U(p)) == W.Read.at(_, Gr.U(p)) : Mu()}; {==}), words.same(p, m, u, b, e))

# LEMMA: the start of a dispatch leaves the words of the memory
def longer(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(m, G.Reg.base(), b), +cp: Capped(two, b, m), z: Hp.Ex(U32, n => {W.Size(m, 1) == Some{n} : Mu()}), h: B.Memory.near(two, m, u)) -> N.Longer(m, u, 1):
  match z h:
    case Tuple{+n, +en} Inl{+e}:
      (n, (en, words.same(U32.to_nat(n), m, u, 1, e)))
    case _ Inr{Tuple{+n, Tuple{+en, Tuple{_, +w}}}}:
      (n, (en, longer.go(U32.to_nat(n), two, m, u, b, eb, cp, w)))

# Longer, as Likes says it
# ------------------------

def words.if(t: Bool, +p: Nat, +i: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.is_eq(i, p) == t : Bool}, x: Mem(m, u, Gr.U(p)), h: Yes(Nat.is_lt(i, 1n+p)), r: Yes(Nat.is_lt(i, p)) -> Mem(m, u, Gr.U(i))) -> Mem(m, u, Gr.U(i)):
  match t:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Mem(m, u, Gr.U(_))
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def words.at(n: Nat, +i: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: Yes(Nat.is_lt(i, n)), w: S.Words.both(n, m, 1, 0n, u, 1, 0n)) -> Mem(m, u, Gr.U(i)):
  match n w:
    case 0n _:
      K.lt.zero(Mem(m, u, Gr.U(i)), i, h)
    case 1n++p Tuple{x, rest}:
      words.if(Nat.is_eq(i, p), p, i, m, u, {==}, x, h, l => words.at(p, i, m, u, l, rest))

# a word of the old memory
def longer.at(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32, w: N.Longer(m, u, 1), h: W.In(m, 1, i)) -> Mem(m, u, i):
  (+n, w1) = w
  (+en, w2) = w1
  (+k, h1) = h
  (+ek, +l) = h1
  +kn = {K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, W.Size(m, 1), Some{n}, Equal.sym(Mu(), W.Size(m, 1), Some{k}, ek), en)) : {k == n : U32}}
  %Ar.as.nat(i) : Mem(m, u, _)
  words.at(U32.to_nat(n), U32.to_nat(i), m, u, (%kn : Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(_))); (%Ng.lt.to(i, k) : Yes(_); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, k), l))), w2)

def memory.at(x: Mu(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +ex: {Me.Read(m, 1, i) == x : Mu()}, w: N.Longer(m, u, 1)) -> Dl.Same(Me.Read(m, 1, i), Me.Read(u, 1, i), False{}, False{}):
  match x:
    case None{}:
      %Equal.sym(Mu(), Me.Read(m, 1, i), None{}, ex) : Dl.Same(_, Me.Read(u, 1, i), False{}, False{})
      Unit{}
    case Some{+y}:
      same.eq(Me.Read(m, 1, i), Me.Read(u, 1, i), False{}, False{}, longer.at(m, u, i, w, K.p2.snd({Sa.Raw(m, 1, i) == Some{y} : Mu()}, W.In(m, 1, i), Sa.raw.read(m, 1, i, y, ex))))

def memory(n: Nat, +f: Dl.Free, +m: Mm.Buffers, +u: Mm.Buffers, +w: N.Longer(m, u, 1)) -> Dl.Each(n, f, m, u, 1):
  match n f:
    case 0n _:
      Unit{}
    case 1n++p Dl.Free{+a, +c, +d, +e}:
      (memory.at(Me.Read(m, 1, Gr.U(p)), m, u, Gr.U(p), {==}, w), memory(p, Dl.Free{a, c, d, e}, m, u, w))

def both.trans1(n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(n, m, 1, 0n, v, 1, 0n), b: S.Words.both(n, v, 1, 0n, u, 1, 0n)) -> S.Words.both(n, m, 1, 0n, u, 1, 0n):
  match n a b:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{x, a1} Tuple{y, b1}:
      (Equal.trans(Mu(), Me.Read(m, 1, Gr.U(p)), Me.Read(v, 1, Gr.U(p)), Me.Read(u, 1, Gr.U(p)), x, y), both.trans1(p, m, v, u, a1, b1))

def longer.trans(+m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(m, v, 1), a: N.Longer(m, v, 1), b: N.Longer(v, u, 1)) -> N.Longer(m, u, 1):
  (+n, a1) = a
  (+en, a2) = a1
  (+k, b1) = b
  (+ek, b2) = b1
  +nk = {K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), Some{k}, ek), Equal.trans(Mu(), W.Size(v, 1), W.Size(m, 1), Some{n}, s, en))) : {k == n : U32}}
  (n, (en, both.trans1(U32.to_nat(n), m, v, u, a2, (%nk : S.Words.both(U32.to_nat(_), v, 1, 0n, u, 1, 0n); b2))))

# Both
# ----

def one(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +e: Eqs(m, u, i)) -> S.Words.both(1n, m, 0, U32.to_nat(i), u, 0, U32.to_nat(i)):
  %Equal.sym(Nat, Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), K.add.zero(U32.to_nat(i))) : Gc.And({Me.Read(m, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : Mu()}, Unit)
  ((%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : Eqs(m, u, _); e), Unit{})

# the word 5 of an answer that waits
def Halves(+waits: Bool, +keep: Bool, +m: Mm.Buffers) -> Data:
  Gc.Alt({waits == False{} : Bool}, K.P2({keep == True{} : Bool}, S.Control.is(m, 5, 0)))

def answer(+m: Mm.Buffers, +u: Mm.Buffers, e: S.Control.is(m, 5, 0), h: Gc.And(S.Words.both(2n, m, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(m, u, 1)))) -> S.Words.both(2n, m, 0, 4n, u, 0, 4n):
  ((e1, _), (g, _)) = h
  (Equal.trans(Mu(), Me.Read(m, 0, 5), Some{0}, Me.Read(u, 0, 5), e, Equal.sym(Mu(), Me.Read(u, 0, 5), Some{0}, g)), (e1, Unit{}))

def waiting(waits: Bool, +keep: Bool, +rest: Ck.Spans(), +m: Mm.Buffers, +u: Mm.Buffers, h: Halves(waits, keep, m), c: Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, m, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(m, u, 1)))), a: Alls(rest, m, u)) -> Alls(Dl.When(waits, 4n, 2n, rest), m, u):
  match waits h c:
    case False{} _ _:
      a
    case True{} Inl{e} _:
      K.ft(Alls(Dl.When(True{}, 4n, 2n, rest), m, u), e)
    case True{} Inr{Tuple{+e, _}} Inl{g}:
      K.ft(Alls(Dl.When(True{}, 4n, 2n, rest), m, u), Equal.trans(Bool, True{}, keep, False{}, Equal.sym(Bool, keep, True{}, e), g))
    case True{} Inr{Tuple{_, e}} Inr{g}:
      (answer(m, u, e, g), a)

def top(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +w: S.Words.both(Nat.sub(Sl.Slice.links(two), 50n), m, 0, 50n, u, 0, 50n), t: Top(Sl.Slice.links(two), m)) -> Top(Sl.Slice.links(two), u):
  (+j, t1) = t
  (+ej, g) = t1
  (+y, +gy) = g
  +le = {(%ej : Yes(Nat.is_le(51n, _)); {==}) : Yes(Nat.is_le(50n, U32.to_nat(j)))}
  +lt = {(%K.add.comm(50n, Nat.sub(Sl.Slice.links(two), 50n)) : Yes(Nat.is_lt(U32.to_nat(j), _)); (%Equal.sym(Nat, Nat.add(50n, Nat.sub(Sl.Slice.links(two), 50n)), Sl.Slice.links(two), K.le.sub(50n, Sl.Slice.links(two), {==})) : Yes(Nat.is_lt(U32.to_nat(j), _)); (%Equal.sym(Nat, Sl.Slice.links(two), 1n+U32.to_nat(j), ej) : Yes(Nat.is_lt(U32.to_nat(j), _)); K.lt.next(U32.to_nat(j))))) : Yes(Nat.is_lt(U32.to_nat(j), Nat.add(Nat.sub(Sl.Slice.links(two), 50n), 50n)))}
  (j, (ej, (y, (%span.at(50n, Nat.sub(Sl.Slice.links(two), 50n), m, u, j, K.and.i(Nat.is_le(50n, U32.to_nat(j)), Nat.is_lt(U32.to_nat(j), Nat.add(Nat.sub(Sl.Slice.links(two), 50n), 50n)), le, lt), w) : {_ == Some{y} : Mu()}; gy))))

# The lane on its way, and the real one
# -------------------------------------

def Kept(+two: Nat, +waits: Bool) -> Ck.Spans():
  Dl.Control.kept(Sl.Slice.links(two), True{}, True{}, waits)

# what holds for the real lane alone. b: its base. keep: as in B.Near. last: whether an answer of the host waits
def Own(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, G.Reg.base(), b), Gc.And(Top(Sl.Slice.links(two), v), Gc.And(Capped(two, b, v), Halves(last, keep, v))))

# the words of a question
def Asked(+keep: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, m, 0, 3n, v, 0, 3n))

# the word 34 says fewer pages than there are
def Less(+m: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, p => Gc.And(S.Control.is(m, 34, x), Gc.And(N.Pages.are(m, 1, p), Yes(U32.is_lt(x, p))))))

# and here no more than that
def Told(+m: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, p => Gc.And(S.Control.is(m, 34, x), Gc.And(N.Pages.are(m, 1, p), Yes(U32.is_le(x, p))))))

# the word 34 is as on the way, or it is the true number. Or both say too little, and then no turn reads it
def Memory.said(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt({Me.Read(m, 0, 34) == Me.Read(v, 0, 34) : Mu()}, Gc.Alt(B.Pages.all(v, 34, 1), Gc.And(Less(m), Told(v))))

# the counts of pages
def Counts(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Memory.said(m, v), B.Pages.near(m, v, 38, 2))

def Buffers(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(N.Longer(m, v, 1), Gc.And(Dl.Whole(m, v, 2), Dl.Whole(m, v, 3)))

# m: the buffers on the way, v: the real ones
def Bond(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Alls(Kept(two, last), m, v), Counts(m, v)), Gc.And(Gc.And(Buffers(m, v), B.Same.size(m, v, 1)), Gc.And(Asked(keep, m, v), Own(two, b, keep, last, v))))

def alls.trans(ps: Ck.Spans(), +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: Alls(ps, m, v), b: Alls(ps, v, u)) -> Alls(ps, m, u):
  match ps a b:
    case Nil{} _ _:
      Unit{}
    case Con{Ck.Span{+i, +n}, +rest} Tuple{x, a1} Tuple{y, b1}:
      (Bh.both.trans(n, m, v, u, i, x, y), alls.trans(rest, m, v, u, a1, b1))

# LEMMA: what the start of a dispatch leaves of control
def near.alls(+keep: Bool, +waits: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, hv: Halves(waits, keep, v), n: So.Near(keep, two, v, u)) -> Alls(Kept(two, waits), v, u):
  ((e0, _), (c, ((w16, (w35, (w39, w50))), (_, ((w96, _), _))))) = n
  waiting(waits, keep, Kept(two, False{}), v, u, hv, c, (one(v, u, 0, e0), (w16, (w35, (w39, (w50, (w96, Unit{})))))))

def near.buffers(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(v, G.Reg.base(), b), +cp: Capped(two, b, v), z: Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()}), n: So.Near(keep, two, v, u)) -> Buffers(v, u):
  (_, (_, (_, (_, (_, (mem, (ar, pr))))))) = n
  (longer(two, v, u, b, eb, cp, z, mem), (ar, pr))

def buffers.trans(+m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(m, v, 1), a: Buffers(m, v), b: Buffers(v, u)) -> Buffers(m, u):
  (a1, (a2, a3)) = a
  (b1, (b2, b3)) = b
  (longer.trans(m, v, u, s, a1, b1), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), a2, b2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), a3, b3)))

# the count of one buffer, when it did not get longer
def count.same(+m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +c: U32, +s: B.Same.size(v, u, c), +e: {Me.Read(v, 0, i) == Me.Read(u, 0, i) : Mu()}, a: B.Pages.near(m, v, i, c)) -> B.Pages.near(m, u, i, c):
  match a:
    case Inl{x}:
      Inl{Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), Me.Read(u, 0, i), x, e)}
    case Inr{Tuple{+y, Tuple{x, Tuple{l, z}}}}:
      Inr{(y, ((%e : {_ == Some{y} : Mu()}; x), (l, Equal.trans(Mu(), W.Size(u, c), W.Size(v, c), Some{U32.mul(y, 16384)}, s, z))))}

def count.near(+m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +c: U32, +s: B.Same.size(v, u, c), h: B.Pages.near(v, u, i, c), a: B.Pages.near(m, v, i, c)) -> B.Pages.near(m, u, i, c):
  match h:
    case Inl{e}:
      count.same(m, v, u, i, c, s, e, a)
    case Inr{x}:
      Inr{x}

def all.move(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +c: U32, +s: B.Same.size(v, u, c), +e: {Me.Read(v, 0, i) == Me.Read(u, 0, i) : Mu()}, a: B.Pages.all(v, i, c)) -> B.Pages.all(u, i, c):
  (y, (x, (l, z))) = a
  (y, ((%e : {_ == Some{y} : Mu()}; x), (l, Equal.trans(Mu(), W.Size(u, c), W.Size(v, c), Some{U32.mul(y, 16384)}, s, z))))

def told.move(+v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(v, u, 1), +e: {Me.Read(v, 0, 34) == Me.Read(u, 0, 34) : Mu()}, a: Told(v)) -> Told(u):
  (x, (p, (h, ((l, z), le)))) = a
  (x, (p, ((%e : {_ == Some{x} : Mu()}; h), ((l, Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{U32.mul(p, 16384)}, s, z)), le))))

def said.same(+m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(v, u, 1), +e: {Me.Read(v, 0, 34) == Me.Read(u, 0, 34) : Mu()}, a: Memory.said(m, v)) -> Memory.said(m, u):
  match a:
    case Inl{x}:
      Inl{Equal.trans(Mu(), Me.Read(m, 0, 34), Me.Read(v, 0, 34), Me.Read(u, 0, 34), x, e)}
    case Inr{Inl{x}}:
      Inr{Inl{all.move(v, u, 34, 1, s, e, x)}}
    case Inr{Inr{Tuple{l, c}}}:
      Inr{Inr{(l, told.move(v, u, s, e, c))}}

def count.memory(+m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(v, u, 1), h: B.Memory.pages(Unit, v, u), a: Memory.said(m, v)) -> Memory.said(m, u):
  match h:
    case Inl{x}:
      Inr{Inl{x}}
    case Inr{Tuple{e, _}}:
      said.same(m, v, u, s, e, a)

def whole.size(+v: Mm.Buffers, +u: Mm.Buffers, +c: U32, +e: Dl.Whole(v, u, c)) -> B.Same.size(v, u, c):
  Equal.sym(Mu(), W.Size(v, c), W.Size(u, c), Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), x => W.Size.of(x), Mm.Buffers.at(v, c), Mm.Buffers.at(u, c), e))

def near.counts(+keep: Bool, +two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(v, u, 1), a: Counts(m, v), n: So.Near(keep, two, v, u)) -> Counts(m, u):
  (a1, a2) = a
  (_, (_, (_, ((p1, p2), (_, (_, (+ar, _))))))) = n
  (count.memory(m, v, u, s, p1, a1), count.near(m, v, u, 38, 2, whole.size(v, u, 2, ar), p2, a2))

def near.asked(keep: Bool, +two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: Asked(keep, m, v), n: So.Near(keep, two, v, u)) -> Asked(keep, m, u):
  match keep a n:
    case False{} _ _:
      Inl{{==}}
    case True{} Inl{e} _:
      K.ft(Asked(True{}, m, u), e)
    case True{} Inr{_} Tuple{_, Tuple{Inl{e}, _}}:
      K.ft(Asked(True{}, m, u), e)
    case True{} Inr{x} Tuple{_, Tuple{Inr{Tuple{y, _}}, _}}:
      Inr{Bh.both.trans(2n, m, v, u, 3n, x, y)}

def halves.near(last: Bool, +keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, a: Halves(last, keep, v), n: So.Near(keep, two, v, u)) -> Halves(last, keep, u):
  match last a n:
    case False{} _ _:
      Inl{{==}}
    case True{} Inl{e} _:
      K.ft(Halves(True{}, keep, u), e)
    case True{} Inr{Tuple{+e, _}} Tuple{_, Tuple{Inl{g}, _}}:
      K.ft(Halves(True{}, keep, u), Equal.trans(Bool, True{}, keep, False{}, Equal.sym(Bool, keep, True{}, e), g))
    case True{} Inr{Tuple{+e, _}} Tuple{_, Tuple{Inr{Tuple{_, Tuple{g, _}}}, _}}:
      Inr{(e, g)}

def capped.of(+two: Nat, +b: U32, +v: Mm.Buffers, +u: Mm.Buffers, +w: N.Longer(v, u, 1), +e: {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Mu()}, h: Capped(two, b, v)) -> Capped(two, b, u):
  (+o, (+a, +c)) = h
  (o, ((%e : {_ == Some{o} : Mu()}; a), (%longer.at(v, u, Spare(b), w, K.p2.snd({Sa.Raw(v, 1, Spare(b)) == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}, W.In(v, 1, Spare(b)), Sa.raw.read(v, 1, Spare(b), U32.from_nat(Se.Cap.of(o)), c))) : {_ == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}; c)))

def near.own(+keep: Bool, +last: Bool, +two: Nat, +b: U32, +v: Mm.Buffers, +u: Mm.Buffers, +w: N.Longer(v, u, 1), h: Own(two, b, keep, last, v), +n: So.Near(keep, two, v, u)) -> Own(two, b, keep, last, u):
  (+eb, (t, (c, a))) = h
  (_, (_, ((_, (_, (_, +w50))), (_, ((_, +e), _))))) = n
  ((%span.at(50n, Nat.sub(Sl.Slice.links(two), 50n), v, u, G.Reg.base(), {==}, w50) : {_ == Some{b} : Mu()}; eb), (top(two, v, u, w50, t), (capped.of(two, b, v, u, w, e, c), halves.near(last, keep, two, v, u, a, n))))

def own.base(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +v: Mm.Buffers, h: Own(two, b, keep, last, v)) -> S.Control.is(v, G.Reg.base(), b):
  (x, _) = h
  x

def own.top(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +v: Mm.Buffers, h: Own(two, b, keep, last, v)) -> Top(Sl.Slice.links(two), v):
  (_, (x, _)) = h
  x

def own.cap(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +v: Mm.Buffers, h: Own(two, b, keep, last, v)) -> Capped(two, b, v):
  (_, (_, (x, _))) = h
  x

def own.half(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +v: Mm.Buffers, h: Own(two, b, keep, last, v)) -> Halves(last, keep, v):
  (_, (_, (_, x))) = h
  x

def buffers.longer(+m: Mm.Buffers, +v: Mm.Buffers, h: Buffers(m, v)) -> N.Longer(m, v, 1):
  (x, _) = h
  x

def size.real(+m: Mm.Buffers, +v: Mm.Buffers, h: N.Longer(m, v, 1), +s: B.Same.size(m, v, 1)) -> Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()}):
  (+n, h1) = h
  (+e, _) = h1
  (n, Equal.trans(Mu(), W.Size(v, 1), W.Size(m, 1), Some{n}, s, e))

def buffers.size(+m: Mm.Buffers, +v: Mm.Buffers, h: Buffers(m, v), +s: B.Same.size(m, v, 1)) -> Hp.Ex(U32, n => {W.Size(v, 1) == Some{n} : Mu()}):
  size.real(m, v, buffers.longer(m, v, h), s)

# LEMMA: behind the start of a dispatch that gives the memory no new pages
def bond.near(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, h: Bond(two, b, keep, last, m, v), +n: So.Near(keep, two, v, u), +s: B.Same.size(v, u, 1)) -> Bond(two, b, keep, last, m, u):
  ((al, co), ((+bu, +sz), (ak, +ow))) = h
  +bv = {near.buffers(keep, two, v, u, b, own.base(two, b, keep, last, v, ow), own.cap(two, b, keep, last, v, ow), buffers.size(m, v, bu, sz), n) : Buffers(v, u)}
  ((alls.trans(Kept(two, last), m, v, u, al, near.alls(keep, last, two, v, u, own.half(two, b, keep, last, v, ow), n)), near.counts(keep, two, m, v, u, s, co, n)),
    ((buffers.trans(m, v, u, sz, bu, bv), Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), W.Size(m, 1), s, sz)), (near.asked(keep, two, m, v, u, ak, n), near.own(keep, last, two, b, v, u, buffers.longer(v, u, bv), ow, n))))
