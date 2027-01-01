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

def control(+links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +spare: U32, +m: Mm.Buffers, +u: Mm.Buffers, +h: Alls(Dl.Control.kept(links, thirty, eight, waits), m, u), +t: Top(links, u), n: Nat) -> Dl.Each(n, Dl.Free{links, thirty, eight, waits, spare}, m, u, 0):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (control.if(Ck.In(Dl.Control.kept(links, thirty, eight, waits), U32.to_nat(Gr.U(p))), links, thirty, eight, waits, m, u, Gr.U(p), {==}, h, t), control(links, thirty, eight, waits, spare, m, u, h, t, p))

# The memory
# ----------

# the spare word, for the base b of the first lane
def Spare(+b: U32) -> U32:
  U32.sub(U32.shrn(b, 2n), 2)

def Mem(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {Me.Read(m, 1, i) == Me.Read(u, 1, i) : Mu()}

# the word i of the memory: the same, or the spare one and there
def Cell(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32) -> Data:
  Gc.Alt(Mem(m, u, i), K.P2({i == Spare(b) : U32}, Some.at(u, 1, i)))

def cell.spare(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +eb: S.Control.is(m, G.Reg.base(), b), h: B.Spare.is(m, i), g: Some.at(u, 1, i)) -> Cell(m, u, b, i):
  (+c, h1) = h
  (+ec, e) = h1
  Inr{((%K.some.inj(U32, c, b, Equal.trans(Mu(), Some{c}, Me.Read(m, 0, G.Reg.base()), Some{b}, Equal.sym(Mu(), Me.Read(m, 0, G.Reg.base()), Some{c}, ec), eb)) : {i == U32.sub(U32.shrn(_, 2n), 2) : U32}; e), g)}

def cell.of(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +eb: S.Control.is(m, G.Reg.base(), b), h: Gc.Alt(Mem(m, u, i), Gc.And(B.Spare.is(m, i), {Me.Read(u, 1, i) == Some{B.Spare.most()} : Mu()}))) -> Cell(m, u, b, i):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{s, e}}:
      cell.spare(m, u, b, i, eb, s, (B.Spare.most(), e))

def words.if(t: Bool, +p: Nat, +i: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +e: {Nat.is_eq(i, p) == t : Bool}, x: Cell(m, u, b, Gr.U(p)), h: Yes(Nat.is_lt(i, 1n+p)), r: Yes(Nat.is_lt(i, p)) -> Cell(m, u, b, Gr.U(i))) -> Cell(m, u, b, Gr.U(i)):
  match t:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Cell(m, u, b, Gr.U(_))
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def words.at(n: Nat, +i: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(m, G.Reg.base(), b), h: Yes(Nat.is_lt(i, n)), w: B.Memory.words(n, m, u)) -> Cell(m, u, b, Gr.U(i)):
  match n w:
    case 0n _:
      K.lt.zero(Cell(m, u, b, Gr.U(i)), i, h)
    case 1n++p Tuple{x, rest}:
      words.if(Nat.is_eq(i, p), p, i, m, u, b, {==}, cell.of(m, u, b, Gr.U(p), eb, x), h, l => words.at(p, i, m, u, b, eb, l, rest))

# a word of the old memory
def cell.long(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +eb: S.Control.is(m, G.Reg.base(), b), +n: U32, +en: {W.Size(m, 1) == Some{n} : Mu()}, w: B.Memory.words(U32.to_nat(n), m, u), h: W.In(m, 1, i)) -> Cell(m, u, b, i):
  (+k, h1) = h
  (+ek, +l) = h1
  +kn = {K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, W.Size(m, 1), Some{n}, Equal.sym(Mu(), W.Size(m, 1), Some{k}, ek), en)) : {k == n : U32}}
  %Ar.as.nat(i) : Cell(m, u, b, _)
  words.at(U32.to_nat(n), U32.to_nat(i), m, u, b, eb, (%kn : Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(_))); (%Ng.lt.to(i, k) : Yes(_); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, k), l))), w)

def cell.same(+x: Mu(), +y: Mu(), +i: U32, +s: U32, h: Gc.Alt({x == y : Mu()}, K.P2({i == s : U32}, Sigma<&2, &2, U32, z => {y == Some{z} : Mu()}>))) -> Dl.Same(x, y, U32.is_eq(i, s), False{}):
  match h:
    case Inl{e}:
      same.eq(x, y, U32.is_eq(i, s), False{}, e)
    case Inr{Tuple{e, g}}:
      %e : Dl.Same(x, y, U32.is_eq(i, _), False{})
      %Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : Dl.Same(x, y, _, False{})
      same.free(x, y, False{}, Inr{g})

def memory.at(x: Mu(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +ex: {Me.Read(m, 1, i) == x : Mu()}, k: W.In(m, 1, i) -> Cell(m, u, b, i)) -> Dl.Same(Me.Read(m, 1, i), Me.Read(u, 1, i), U32.is_eq(i, Spare(b)), False{}):
  match x:
    case None{}:
      %Equal.sym(Mu(), Me.Read(m, 1, i), None{}, ex) : Dl.Same(_, Me.Read(u, 1, i), U32.is_eq(i, Spare(b)), False{})
      Unit{}
    case Some{+y}:
      cell.same(Me.Read(m, 1, i), Me.Read(u, 1, i), i, Spare(b), k(K.p2.snd({Sa.Raw(m, 1, i) == Some{y} : Mu()}, W.In(m, 1, i), Sa.raw.read(m, 1, i, y, ex))))

def memory.long(n: Nat, +links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(m, G.Reg.base(), b), +z: U32, +en: {W.Size(m, 1) == Some{z} : Mu()}, +w: B.Memory.words(U32.to_nat(z), m, u)) -> Dl.Each(n, Dl.Free{links, thirty, eight, waits, Spare(b)}, m, u, 1):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (memory.at(Me.Read(m, 1, Gr.U(p)), m, u, b, Gr.U(p), {==}, h => cell.long(m, u, b, Gr.U(p), eb, z, en, w, h)), memory.long(p, links, thirty, eight, waits, m, u, b, eb, z, en, w))

# LEMMA
def memory(+n: Nat, +links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(m, G.Reg.base(), b), h: B.Memory.near(m, u)) -> Dl.Each(n, Dl.Free{links, thirty, eight, waits, Spare(b)}, m, u, 1):
  match h:
    case Inl{e}:
      Dl.each.whole(n, Dl.Free{links, thirty, eight, waits, Spare(b)}, m, u, 1, e)
    case Inr{Tuple{+z, Tuple{+en, Tuple{_, +w}}}}:
      memory.long(n, links, thirty, eight, waits, m, u, b, eb, z, en, w)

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

# the free words behind the start of a dispatch
def Loose(+two: Nat, +waits: Bool, +b: U32) -> Dl.Free:
  Dl.Free{Sl.Slice.links(two), True{}, True{}, waits, Spare(b)}

# LEMMA
def likes(+keep: Bool, +waits: Bool, +two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +eb: S.Control.is(m, G.Reg.base(), b), hv: Halves(waits, keep, m), t: Top(Sl.Slice.links(two), m), n: So.Near(keep, two, m, u), ar: Dl.Whole(m, u, 2)) -> Dl.Likes(Loose(two, waits, b), m, u):
  (e0, (c, ((w16, (w35, (w39, +w50))), (_, (w96, (mem, (_, pr))))))) = n
  (U32.to_nat(1073741824), ({==}, (control(Sl.Slice.links(two), True{}, True{}, waits, Spare(b), m, u, waiting(waits, keep, Dl.Control.kept(Sl.Slice.links(two), True{}, True{}, False{}), m, u, hv, c, (one(m, u, 0, e0), (w16, (w35, (w39, (w50, (w96, Unit{}))))))), top(two, m, u, w50, t), U32.to_nat(1073741824)),
    (memory(U32.to_nat(1073741824), Sl.Slice.links(two), True{}, True{}, waits, m, u, b, eb, mem), (ar, pr)))))
