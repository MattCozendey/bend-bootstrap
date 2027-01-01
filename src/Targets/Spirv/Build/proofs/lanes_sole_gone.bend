# No two lanes without a task waited for the same offer, and it stays so
# =====================================================================
#
# Gone.sole of ./lanes_sole.bend from the memory u and the lanes ls with a task to the memory w and the lanes lt. A lane may keep its words or stop to be gone; it may get a task, but not lose one (thin).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_sole.bend as So
import ./lanes_sole_law.bend as Ol

def Nats() -> Data:
  List<&2, Nat>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The words that count
# --------------------

# the lane m has the same words qs in u and w
def Same.at(qs: Nats(), +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{+q, rest}:
      Gc.And({Bt.Slot(w, two, m, q) == Bt.Slot(u, two, m, q) : Mu()}, Same.at(rest, u, w, two, m))

# the epoch, what the lane does, how many entries it has, and the words that name their records
def Words() -> Nats():
  [47n, 17n, 20n, 62n, 64n, 66n, 68n, 70n, 72n, 74n, 76n, 78n]

# the words of the entries
def entry(j: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, h: Gc.Le(j, 8n), s: Same.at(Words(), u, w, two, m)) -> {Bt.Slot(w, two, m, Nat.add(62n, Nat.double(j))) == Bt.Slot(u, two, m, Nat.add(62n, Nat.double(j))) : Mu()}:
  match j h s:
    case 0n _ Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a
    case 1n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a
    case 2n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      a
    case 3n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}:
      a
    case 4n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}:
      a
    case 5n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}:
      a
    case 6n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}:
      a
    case 7n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}:
      a
    case 8n _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}}}}}}:
      a
    case 9n++(+k) h _:
      K.ff({Bt.Slot(w, two, m, Nat.add(62n, Nat.double(9n+k))) == Bt.Slot(u, two, m, Nat.add(62n, Nat.double(9n+k))) : Mu()}, h)

def link(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, +i: U32, e: {Bt.Slot(w, two, m, U32.to_nat(i)) == Bt.Slot(u, two, m, U32.to_nat(i)) : Mu()}) -> {So.Link(w, two, m, i) == So.Link(u, two, m, i) : U32}:
  Equal.cong(Mu(), U32, x => Maybe.default(&2, U32, x, 0), Bt.Slot(w, two, m, U32.to_nat(i)), Bt.Slot(u, two, m, U32.to_nat(i)), e)

# the lane m leaves
def Is(+a: U32, +b: U32, +c: U32, +e: U32) -> Bool:
  Bool.and(U32.is_eq(a, e), Bool.and(U32.is_eq(b, 4), Nat.is_le(U32.to_nat(c), 8n)))

def Left(+bs: Mm.Buffers, +two: Nat, +e: U32, +m: Nat) -> Bool:
  Is(So.Link(bs, two, m, G.At.epoch()), So.Link(bs, two, m, 17), So.Link(bs, two, m, 20), e)

def left(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, s: Same.at(Words(), u, w, two, m)) -> {Left(w, two, e, m) == Left(u, two, e, m) : Bool}:
  match s:
    case Tuple{a, Tuple{b, Tuple{c, _}}}:
      %Equal.sym(U32, So.Link(w, two, m, G.At.epoch()), So.Link(u, two, m, G.At.epoch()), link(u, w, two, m, G.At.epoch(), a)) : {Is(_, So.Link(w, two, m, 17), So.Link(w, two, m, 20), e) == Left(u, two, e, m) : Bool}
      %Equal.sym(U32, So.Link(w, two, m, 17), So.Link(u, two, m, 17), link(u, w, two, m, 17, b)) : {Is(So.Link(u, two, m, G.At.epoch()), _, So.Link(w, two, m, 20), e) == Left(u, two, e, m) : Bool}
      %Equal.sym(U32, So.Link(w, two, m, 20), So.Link(u, two, m, 20), link(u, w, two, m, 20, c)) : {Is(So.Link(u, two, m, G.At.epoch()), So.Link(u, two, m, 17), _, e) == Left(u, two, e, m) : Bool}
      {==}

def count(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, s: Same.at(Words(), u, w, two, m)) -> {So.Link(w, two, m, 20) == So.Link(u, two, m, 20) : U32}:
  match s:
    case Tuple{_, Tuple{_, Tuple{c, _}}}:
      link(u, w, two, m, 20, c)

def Named(x: Mu()) -> Nat:
  U32.to_nat(U32.shrn(Maybe.default(&2, U32, x, 0), 3n))

def id(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, +s: Same.at(Words(), u, w, two, m), +h: Gc.Le(U32.to_nat(So.Link(u, two, m, 20)), 8n)) -> {So.Gone.id(w, two, m) == So.Gone.id(u, two, m) : Nat}:
  +j = {U32.to_nat(So.Link(u, two, m, 20)) : Nat}
  %Equal.sym(U32, So.Link(w, two, m, 20), So.Link(u, two, m, 20), count(u, w, two, m, s)) : {Named(Bt.Slot(w, two, m, Nat.add(62n, Nat.double(U32.to_nat(_))))) == So.Gone.id(u, two, m) : Nat}
  Equal.cong(Mu(), Nat, x => Named(x), Bt.Slot(w, two, m, Nat.add(62n, Nat.double(j))), Bt.Slot(u, two, m, Nat.add(62n, Nat.double(j))), entry(j, u, w, two, m, h, s))

# One lane
# --------

# the lane m is not gone at w, or it was so at u, and waited for the same
def Step(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats(), +m: Nat) -> Data:
  Gc.Alt(No(So.Gone.is(w, two, e, lt, m)), Gc.And(S.Yes(So.Gone.is(u, two, e, ls, m)), {So.Gone.id(w, two, m) == So.Gone.id(u, two, m) : Nat}))

def both(b: Bool, e: S.Yes(b), h: S.Yes(Bool.not(b))) -> Empty:
  match b e h:
    case False{} e _:
      K.ff(Empty, e)
    case True{} _ h:
      K.ff(Empty, h)

def not.more(a: Bool, +b: Bool, f: S.Yes(a) -> S.Yes(b), h: S.Yes(Bool.not(b))) -> S.Yes(Bool.not(a)):
  match a f:
    case False{} _:
      {==}
    case True{} f:
      Empty.absurd(S.Yes(Bool.not(True{})), both(b, f({==}), h))

def step.if(b: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats(), +m: Nat, +q: {So.Gone.is(w, two, e, lt, m) == b : Bool}, +s: Same.at(Words(), u, w, two, m), f: S.Yes(S.Nats.has(ls, m)) -> S.Yes(S.Nats.has(lt, m))) -> Step(u, w, two, e, ls, lt, m):
  match b q f:
    case False{} q _:
      Inl{q}
    case True{} +q f:
      +a = {(%left(u, w, two, e, m, s) : S.Yes(_); K.and.l(Left(w, two, e, m), Bool.not(S.Nats.has(lt, m)), q)) : S.Yes(Left(u, two, e, m))}
      Inr{(K.and.i(Left(u, two, e, m), Bool.not(S.Nats.has(ls, m)), a, not.more(S.Nats.has(ls, m), S.Nats.has(lt, m), f, K.and.r(Left(w, two, e, m), Bool.not(S.Nats.has(lt, m)), q))),
        id(u, w, two, m, s, K.and.r(U32.is_eq(So.Link(u, two, m, 17), 4), Nat.is_le(U32.to_nat(So.Link(u, two, m, 20)), 8n), K.and.r(U32.is_eq(So.Link(u, two, m, G.At.epoch()), e), Bool.and(U32.is_eq(So.Link(u, two, m, 17), 4), Nat.is_le(U32.to_nat(So.Link(u, two, m, 20)), 8n)), a))))}

# LEMMA: it keeps its words, and its task when it has one
def step(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats(), +m: Nat, +s: Same.at(Words(), u, w, two, m), f: S.Yes(S.Nats.has(ls, m)) -> S.Yes(S.Nats.has(lt, m))) -> Step(u, w, two, e, ls, lt, m):
  step.if(So.Gone.is(w, two, e, lt, m), u, w, two, e, ls, lt, m, {==}, s, f)

def and.no.r(a: Bool, +b: Bool, h: No(b)) -> No(Bool.and(a, b)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def and.no.l(a: Bool, +b: Bool, h: No(a)) -> No(Bool.and(a, b)):
  match a h:
    case True{} h:
      K.ft(No(b), h)
    case False{} _:
      {==}

# LEMMA: it has a task
def busy(+w: Mm.Buffers, +two: Nat, +e: U32, +lt: Nats(), +m: Nat, h: S.Yes(S.Nats.has(lt, m))) -> No(So.Gone.is(w, two, e, lt, m)):
  and.no.r(Left(w, two, e, m), Bool.not(S.Nats.has(lt, m)), (%Equal.sym(Bool, S.Nats.has(lt, m), True{}, h) : No(Bool.not(_)); {==}))

# LEMMA: it does something else than to leave
def idle(+w: Mm.Buffers, +two: Nat, +e: U32, +lt: Nats(), +m: Nat, +x: U32, h: Bt.Slot.is(w, two, m, 17n, x), n: No(U32.is_eq(x, 4))) -> No(So.Gone.is(w, two, e, lt, m)):
  +a = {(%Equal.sym(U32, So.Link(w, two, m, 17), x, Equal.cong(Mu(), U32, y => Maybe.default(&2, U32, y, 0), Bt.Slot(w, two, m, 17n), Some{x}, h)) : No(U32.is_eq(_, 4)); n) : No(U32.is_eq(So.Link(w, two, m, 17), 4))}
  and.no.l(Left(w, two, e, m), Bool.not(S.Nats.has(lt, m)), and.no.r(U32.is_eq(So.Link(w, two, m, G.At.epoch()), e), Bool.and(U32.is_eq(So.Link(w, two, m, 17), 4), Nat.is_le(U32.to_nat(So.Link(w, two, m, 20)), 8n)), and.no.l(U32.is_eq(So.Link(w, two, m, 17), 4), Nat.is_le(U32.to_nat(So.Link(w, two, m, 20)), 8n), a)))

# LEMMA: it knows another epoch
def older(+w: Mm.Buffers, +two: Nat, +e: U32, +lt: Nats(), +m: Nat, +x: U32, h: Bt.Slot.is(w, two, m, 47n, x), n: No(U32.is_eq(x, e))) -> No(So.Gone.is(w, two, e, lt, m)):
  +a = {(%Equal.sym(U32, So.Link(w, two, m, G.At.epoch()), x, Equal.cong(Mu(), U32, y => Maybe.default(&2, U32, y, 0), Bt.Slot(w, two, m, 47n), Some{x}, h)) : No(U32.is_eq(_, e)); n) : No(U32.is_eq(So.Link(w, two, m, G.At.epoch()), e))}
  and.no.l(Left(w, two, e, m), Bool.not(S.Nats.has(lt, m)), and.no.l(U32.is_eq(So.Link(w, two, m, G.At.epoch()), e), Bool.and(U32.is_eq(So.Link(w, two, m, 17), 4), Nat.is_le(U32.to_nat(So.Link(w, two, m, 20)), 8n)), a))

# All lanes
# ---------

def Steps(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++m:
      Gc.And(Step(u, w, two, e, ls, lt, m), Steps(m, u, w, two, e, ls, lt))

def Pick(b: Bool, +z: Nat, +xs: Nats()) -> Nats():
  Bool.pick(Nats(), b, Con{z, xs}, xs)

def or.more(c: Bool, +a: Bool, +b: Bool, f: S.Yes(a) -> S.Yes(b), h: S.Yes(Bool.or(c, a))) -> S.Yes(Bool.or(c, b)):
  match c h:
    case True{} _:
      {==}
    case False{} h:
      f(h)

def has.pick(b: Bool, +z: Nat, +ys: Nats(), +x: Nat, h: S.Yes(S.Nats.has(ys, x))) -> S.Yes(S.Nats.has(Pick(b, z, ys), x)):
  match b:
    case True{}:
      Ol.or.r(Nat.is_eq(x, z), S.Nats.has(ys, x), h)
    case False{}:
      h

def old.if(b: Bool, c: Bool, +z: Nat, +y: Nat, +xs: Nats(), +ys: Nats(), +x: Nat, s: Gc.Alt(No(b), Gc.And(S.Yes(c), {z == y : Nat})), f: S.Yes(S.Nats.has(xs, x)) -> S.Yes(S.Nats.has(ys, x)), h: S.Yes(S.Nats.has(Pick(b, z, xs), x))) -> S.Yes(S.Nats.has(Pick(c, y, ys), x)):
  match b c s h:
    case False{} c _ h:
      has.pick(c, y, ys, x, f(h))
    case True{} c Inl{n} _:
      K.ft(S.Yes(S.Nats.has(Pick(c, y, ys), x)), n)
    case True{} True{} Inr{Tuple{_, +e}} h:
      or.more(Nat.is_eq(x, y), S.Nats.has(xs, x), S.Nats.has(ys, x), f, (%e : S.Yes(Bool.or(Nat.is_eq(x, _), S.Nats.has(xs, x))); h))
    case True{} False{} Inr{Tuple{a, _}} _:
      K.ff(S.Yes(S.Nats.has(ys, x)), a)

def old(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats(), +x: Nat, t: Steps(n, u, w, two, e, ls, lt), h: S.Yes(S.Nats.has(So.Gones(n, w, two, e, lt), x))) -> S.Yes(S.Nats.has(So.Gones(n, u, two, e, ls), x)):
  match n t h:
    case 0n _ h:
      h
    case 1n++(+m) Tuple{a, r} h:
      old.if(So.Gone.is(w, two, e, lt, m), So.Gone.is(u, two, e, ls, m), So.Gone.id(w, two, m), So.Gone.id(u, two, m), So.Gones(m, w, two, e, lt), So.Gones(m, u, two, e, ls), x, a, y => old(m, u, w, two, e, ls, lt, x, r, y), h)

def once.if(b: Bool, c: Bool, +z: Nat, +y: Nat, +xs: Nats(), +ys: Nats(), s: Gc.Alt(No(b), Gc.And(S.Yes(c), {z == y : Nat})), f: S.Yes(S.Nats.has(xs, z)) -> S.Yes(S.Nats.has(ys, z)), g: S.Yes(S.Nats.once(ys)) -> S.Yes(S.Nats.once(xs)), h: S.Yes(S.Nats.once(Pick(c, y, ys)))) -> S.Yes(S.Nats.once(Pick(b, z, xs))):
  match b c s h:
    case False{} c _ h:
      g(Ol.front.rest(c, ys, y, h))
    case True{} c Inl{n} _:
      K.ft(S.Yes(S.Nats.once(Pick(True{}, z, xs))), n)
    case True{} True{} Inr{Tuple{_, +e}} +k:
      K.and.i(Bool.not(S.Nats.has(xs, z)), S.Nats.once(xs), not.more(S.Nats.has(xs, z), S.Nats.has(ys, z), f, (%Equal.sym(Nat, z, y, e) : S.Yes(Bool.not(S.Nats.has(ys, _))); K.and.l(Bool.not(S.Nats.has(ys, y)), S.Nats.once(ys), k))), g(K.and.r(Bool.not(S.Nats.has(ys, y)), S.Nats.once(ys), k)))
    case True{} False{} Inr{Tuple{a, _}} _:
      K.ff(S.Yes(S.Nats.once(Con{z, xs})), a)

def once(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats(), t: Steps(n, u, w, two, e, ls, lt), h: S.Yes(S.Nats.once(So.Gones(n, u, two, e, ls)))) -> S.Yes(S.Nats.once(So.Gones(n, w, two, e, lt))):
  match n t h:
    case 0n _ h:
      h
    case 1n++(+m) Tuple{a, +r} h:
      once.if(So.Gone.is(w, two, e, lt, m), So.Gone.is(u, two, e, ls, m), So.Gone.id(w, two, m), So.Gone.id(u, two, m), So.Gones(m, w, two, e, lt), So.Gones(m, u, two, e, ls), a, y => old(m, u, w, two, e, ls, lt, So.Gone.id(w, two, m), r, y), y => once(m, u, w, two, e, ls, lt, r, y), h)

# LEMMA
def thin(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +ls: Nats(), +lt: Nats(), t: Steps(U32.to_nat(G.Lanes()), u, w, two, e, ls, lt), h: So.Gone.sole(u, two, e, ls)) -> So.Gone.sole(w, two, e, lt):
  once(U32.to_nat(G.Lanes()), u, w, two, e, ls, lt, t, h)
