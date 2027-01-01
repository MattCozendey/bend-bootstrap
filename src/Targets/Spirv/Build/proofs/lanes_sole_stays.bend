# That no two lanes owe the same offer stays so
# =============================================
#
# For Sole of ./lanes_sole.bend, from the buffers bs and the epoch e to the buffers cs and the epoch d.
# LEMMA stays: each lane owes nothing after, or owes the same as before.
# LEMMA begins: so does each lane but l, which owes the offer id now, and no lane owed id before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sole.bend as Ec

def Id(+a: U32) -> Nat:
  Ec.Place(U32.sub(a, 8))

def With(+c: Bool, +a: U32, +l: Nat, +r: Ec.Lates()) -> Ec.Lates():
  Bool.pick(Ec.Lates(), c, Con{Ec.Late{Id(a), l}, r}, r)

def No(+xs: Ec.Lates(), +x: Nat) -> Data:
  {S.Nats.has(Ec.Ids(xs), x) == False{} : Bool}

def One(+xs: Ec.Lates()) -> Data:
  {S.Nats.once(Ec.Ids(xs)) == True{} : Bool}

# what one lane owes: nothing, or the same as before
def At(+c: Bool, +a: U32, +d: Bool, +b: U32) -> Data:
  Gc.Alt({d == False{} : Bool}, Gc.And({d == c : Bool}, {b == a : U32}))

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a h:
    case False{} h:
      ({==}, h)
    case True{} h:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)

def no.rest(c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), +x: Nat, h: No(With(c, a, l, r), x)) -> No(r, x):
  match c h:
    case False{} h:
      h
    case True{} h:
      K.p2.snd({Nat.is_eq(x, Id(a)) == False{} : Bool}, No(r, x), or.no(Nat.is_eq(x, Id(a)), S.Nats.has(Ec.Ids(r), x), h))

def no.con(+a: U32, +l: Nat, +r: Ec.Lates(), +x: Nat, +e: {Nat.is_eq(x, Id(a)) == False{} : Bool}, +h: No(r, x)) -> No(With(True{}, a, l, r), x):
  %Equal.sym(Bool, Nat.is_eq(x, Id(a)), False{}, e) : {Bool.or(_, S.Nats.has(Ec.Ids(r), x)) == False{} : Bool}
  h

def no.same(c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), +q: Ec.Lates(), +x: Nat, h: No(With(c, a, l, r), x), g: No(q, x)) -> No(With(c, a, l, q), x):
  match c h:
    case False{} _:
      g
    case True{} h:
      no.con(a, l, q, x, K.p2.fst({Nat.is_eq(x, Id(a)) == False{} : Bool}, No(r, x), or.no(Nat.is_eq(x, Id(a)), S.Nats.has(Ec.Ids(r), x), h)), g)

def no.step(+c: Bool, +a: U32, +d: Bool, +b: U32, +l: Nat, +r: Ec.Lates(), +q: Ec.Lates(), +x: Nat, t: At(c, a, d, b), h: No(With(c, a, l, r), x), g: No(q, x)) -> No(With(d, b, l, q), x):
  match t:
    case Inl{e}:
      %Equal.sym(Bool, d, False{}, e) : No(With(_, b, l, q), x)
      g
    case Inr{Tuple{e, f}}:
      %Equal.sym(Bool, d, c, e) : No(With(_, b, l, q), x)
      %Equal.sym(U32, b, a, f) : No(With(c, _, l, q), x)
      no.same(c, a, l, r, q, x, h, g)

def one.rest(c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), h: One(With(c, a, l, r))) -> One(r):
  match c h:
    case False{} h:
      h
    case True{} h:
      K.and.r(Bool.not(S.Nats.has(Ec.Ids(r), Id(a))), S.Nats.once(Ec.Ids(r)), h)

def not.i(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b h:
    case False{} _:
      {==}
    case True{} h:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)

def one.con(+a: U32, +l: Nat, +q: Ec.Lates(), +n: No(q, Id(a)), +g: One(q)) -> One(With(True{}, a, l, q)):
  K.and.i(Bool.not(S.Nats.has(Ec.Ids(q), Id(a))), S.Nats.once(Ec.Ids(q)), not.i(S.Nats.has(Ec.Ids(q), Id(a)), n), g)

def one.same(c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), +q: Ec.Lates(), h: One(With(c, a, l, r)), g: One(q), n: @e: {c == True{} : Bool} -> @m: No(r, Id(a)) -> No(q, Id(a))) -> One(With(c, a, l, q)):
  match c h:
    case False{} _:
      g
    case True{} h:
      one.con(a, l, q, n({==}, K.not.t(S.Nats.has(Ec.Ids(r), Id(a)), K.and.l(Bool.not(S.Nats.has(Ec.Ids(r), Id(a))), S.Nats.once(Ec.Ids(r)), h))), g)

def one.step(+c: Bool, +a: U32, +d: Bool, +b: U32, +l: Nat, +r: Ec.Lates(), +q: Ec.Lates(), t: At(c, a, d, b), h: One(With(c, a, l, r)), g: One(q), n: @e: {c == True{} : Bool} -> @m: No(r, Id(a)) -> No(q, Id(a))) -> One(With(d, b, l, q)):
  match t:
    case Inl{e}:
      %Equal.sym(Bool, d, False{}, e) : One(With(_, b, l, q))
      g
    case Inr{Tuple{e, f}}:
      %Equal.sym(Bool, d, c, e) : One(With(_, b, l, q))
      %Equal.sym(U32, b, a, f) : One(With(c, _, l, q))
      one.same(c, a, l, r, q, h, g, n)

# All lanes
# ---------

def Is(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Bool:
  Ec.Echo.is(bs, two, e, l)

def Owe(+bs: Mm.Buffers, +two: Nat, +l: Nat) -> U32:
  Ec.Link(bs, two, l, G.At.echo())

# what the lane k owes
def Lane(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +k: Nat) -> Data:
  At(Is(bs, two, e, k), Owe(bs, two, k), Is(cs, two, d, k), Owe(cs, two, k))

def Less(n: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++k:
      Gc.And(Lane(bs, cs, two, e, d, k), Less(k, bs, cs, two, e, d))

def less.no(n: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +x: Nat, t: Less(n, bs, cs, two, e, d), h: No(Ec.Echoes(n, bs, two, e), x)) -> No(Ec.Echoes(n, cs, two, d), x):
  match n t h:
    case 0n _ _:
      {==}
    case 1n++k Tuple{t, ts} +h:
      no.step(Is(bs, two, e, k), Owe(bs, two, k), Is(cs, two, d, k), Owe(cs, two, k), k, Ec.Echoes(k, bs, two, e), Ec.Echoes(k, cs, two, d), x, t, h, less.no(k, bs, cs, two, e, d, x, ts, no.rest(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), x, h)))

# LEMMA
def stays(n: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, t: Less(n, bs, cs, two, e, d), h: Ec.Sole(n, bs, two, e)) -> Ec.Sole(n, cs, two, d):
  match n t h:
    case 0n _ _:
      {==}
    case 1n++k Tuple{t, +ts} +h:
      one.step(Is(bs, two, e, k), Owe(bs, two, k), Is(cs, two, d, k), Owe(cs, two, k), k, Ec.Echoes(k, bs, two, e), Ec.Echoes(k, cs, two, d), t, h, stays(k, bs, cs, two, e, d, ts, one.rest(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), h)),
        _ => m => less.no(k, bs, cs, two, e, d, Id(Owe(bs, two, k)), ts, m))

# One lane begins to owe
# ----------------------

def But(q: Bool, x: Data) -> Data:
  match q:
    case True{}:
      Unit
    case False{}:
      x

def Less.but(n: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++k:
      Gc.And(But(Nat.is_eq(l, k), Lane(bs, cs, two, e, d, k)), Less.but(k, l, bs, cs, two, e, d))

# the lane l owes the offer id now
def New(+cs: Mm.Buffers, +two: Nat, +d: U32, +l: Nat, +id: Nat) -> Data:
  Gc.Alt({Is(cs, two, d, l) == False{} : Bool}, {Id(Owe(cs, two, l)) == id : Nat})

def below.if(q: Bool, -x: Data, +e: {q == False{} : Bool}, h: But(q, x)) -> x:
  match q h:
    case True{} _:
      K.ft(x, e)
    case False{} h:
      h

def apart(+k: Nat, +l: Nat, h: Gc.Le(1n+k, l)) -> {Nat.is_eq(l, k) == False{} : Bool}:
  %Q.neq.sym(k, l) : {_ == False{} : Bool}
  K.lt.ne(k, l, K.le.lt(k, l, h))

# the lanes below l
def below(n: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +le: Gc.Le(n, l), h: Less.but(n, l, bs, cs, two, e, d)) -> Less(n, bs, cs, two, e, d):
  match n h:
    case 0n _:
      Unit{}
    case 1n++k Tuple{a, r}:
      (below.if(Nat.is_eq(l, k), Lane(bs, cs, two, e, d, k), apart(k, l, le), a), below(k, l, bs, cs, two, e, d, K.le.trans(k, 1n+k, l, K.le.succ(k, k, K.le.refl(k)), le), r))

def no.new(c: Bool, +b: U32, +l: Nat, +q: Ec.Lates(), +x: Nat, +id: Nat, +ne: {Nat.is_eq(x, id) == False{} : Bool}, h: {Id(b) == id : Nat}, +g: No(q, x)) -> No(With(c, b, l, q), x):
  match c:
    case False{}:
      g
    case True{}:
      no.con(b, l, q, x, (%Equal.sym(Nat, Id(b), id, h) : {Nat.is_eq(x, _) == False{} : Bool}; ne), g)

def no.new.of(+c: Bool, +b: U32, +l: Nat, +q: Ec.Lates(), +x: Nat, +id: Nat, +ne: {Nat.is_eq(x, id) == False{} : Bool}, h: Gc.Alt({c == False{} : Bool}, {Id(b) == id : Nat}), +g: No(q, x)) -> No(With(c, b, l, q), x):
  match h:
    case Inl{e}:
      %Equal.sym(Bool, c, False{}, e) : No(With(_, b, l, q), x)
      g
    case Inr{h}:
      no.new(c, b, l, q, x, id, ne, h, g)

def one.new(c: Bool, +b: U32, +l: Nat, +q: Ec.Lates(), +id: Nat, h: {Id(b) == id : Nat}, +n: No(q, id), +g: One(q)) -> One(With(c, b, l, q)):
  match c:
    case False{}:
      g
    case True{}:
      one.con(b, l, q, (%Equal.sym(Nat, Id(b), id, h) : No(q, _); n), g)

def one.new.of(+c: Bool, +b: U32, +l: Nat, +q: Ec.Lates(), +id: Nat, h: Gc.Alt({c == False{} : Bool}, {Id(b) == id : Nat}), +n: No(q, id), +g: One(q)) -> One(With(c, b, l, q)):
  match h:
    case Inl{e}:
      %Equal.sym(Bool, c, False{}, e) : One(With(_, b, l, q))
      g
    case Inr{h}:
      one.new(c, b, l, q, id, h, n, g)

def but.no.if(s: Bool, +k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +x: Nat, +id: Nat, +ne: {Nat.is_eq(x, id) == False{} : Bool}, +es: {Nat.is_eq(l, k) == s : Bool}, t: But(s, Lane(bs, cs, two, e, d, k)), +nw: New(cs, two, d, l, id), h: No(Ec.Echoes(1n+k, bs, two, e), x), +g: No(Ec.Echoes(k, cs, two, d), x)) -> No(Ec.Echoes(1n+k, cs, two, d), x):
  match s t:
    case False{} t:
      no.step(Is(bs, two, e, k), Owe(bs, two, k), Is(cs, two, d, k), Owe(cs, two, k), k, Ec.Echoes(k, bs, two, e), Ec.Echoes(k, cs, two, d), x, t, h, g)
    case True{} _:
      no.new.of(Is(cs, two, d, k), Owe(cs, two, k), k, Ec.Echoes(k, cs, two, d), x, id, ne, (%K.eq.nat(l, k, es) : New(cs, two, d, _, id); nw), g)

def but.no(n: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +x: Nat, +id: Nat, +ne: {Nat.is_eq(x, id) == False{} : Bool}, +nw: New(cs, two, d, l, id), t: Less.but(n, l, bs, cs, two, e, d), h: No(Ec.Echoes(n, bs, two, e), x)) -> No(Ec.Echoes(n, cs, two, d), x):
  match n t h:
    case 0n _ _:
      {==}
    case 1n++k Tuple{t, ts} +h:
      but.no.if(Nat.is_eq(l, k), k, l, bs, cs, two, e, d, x, id, ne, {==}, t, nw, h, but.no(k, l, bs, cs, two, e, d, x, id, ne, nw, ts, no.rest(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), x, h)))

# another lane owes another offer
def other(c: Bool, +a: U32, +l: Nat, +r: Ec.Lates(), +id: Nat, h: No(With(c, a, l, r), id), e: {c == True{} : Bool}) -> {Nat.is_eq(Id(a), id) == False{} : Bool}:
  match c h:
    case False{} _:
      K.ff({Nat.is_eq(Id(a), id) == False{} : Bool}, e)
    case True{} h:
      %Q.neq.sym(id, Id(a)) : {_ == False{} : Bool}
      K.p2.fst({Nat.is_eq(id, Id(a)) == False{} : Bool}, No(r, id), or.no(Nat.is_eq(id, Id(a)), S.Nats.has(Ec.Ids(r), id), h))

def begins.if(s: Bool, +k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +id: Nat, +es: {Nat.is_eq(l, k) == s : Bool}, t: But(s, Lane(bs, cs, two, e, d, k)), +ts: Less.but(k, l, bs, cs, two, e, d), +nw: New(cs, two, d, l, id), +n: No(Ec.Echoes(1n+k, bs, two, e), id), h: Ec.Sole(1n+k, bs, two, e), +g: One(Ec.Echoes(k, cs, two, d))) -> Ec.Sole(1n+k, cs, two, d):
  match s t:
    case False{} t:
      one.step(Is(bs, two, e, k), Owe(bs, two, k), Is(cs, two, d, k), Owe(cs, two, k), k, Ec.Echoes(k, bs, two, e), Ec.Echoes(k, cs, two, d), t, h, g,
        c => m => but.no(k, l, bs, cs, two, e, d, Id(Owe(bs, two, k)), id, other(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), id, n, c), nw, ts, m))
    case True{} _:
      one.new.of(Is(cs, two, d, k), Owe(cs, two, k), k, Ec.Echoes(k, cs, two, d), id, (%K.eq.nat(l, k, es) : New(cs, two, d, _, id); nw),
        less.no(k, bs, cs, two, e, d, id, below(k, l, bs, cs, two, e, d, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, es)) : Gc.Le(k, _); K.le.refl(k)), ts), no.rest(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), id, n)), g)

# LEMMA
def begins(n: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +e: U32, +d: U32, +id: Nat, +nw: New(cs, two, d, l, id), t: Less.but(n, l, bs, cs, two, e, d), +o: No(Ec.Echoes(n, bs, two, e), id), h: Ec.Sole(n, bs, two, e)) -> Ec.Sole(n, cs, two, d):
  match n t o h:
    case 0n _ _ _:
      {==}
    case 1n++k Tuple{t, +ts} +o +h:
      begins.if(Nat.is_eq(l, k), k, l, bs, cs, two, e, d, id, {==}, t, ts, nw, o, h, begins(k, l, bs, cs, two, e, d, id, nw, ts, no.rest(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), id, o), one.rest(Is(bs, two, e, k), Owe(bs, two, k), k, Ec.Echoes(k, bs, two, e), h)))
