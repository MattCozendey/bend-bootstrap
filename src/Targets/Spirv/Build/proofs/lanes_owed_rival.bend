import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_sole.bend as So
import ./lanes_sole_law.bend as Ol
import ./lanes_own_view.bend as Ov

# Two lanes that owe a half owe it to two records
# ===============================================

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Nats() -> Data:
  List<&2, Nat>

def more(b: Bool, +xs: Nats(), +z: Nat, +y: Nat, h: S.Yes(S.Nats.has(xs, y))) -> S.Yes(S.Nats.has(Ol.Front(b, z, xs), y)):
  match b:
    case False{}:
      h
    case True{}:
      Ol.or.r(Nat.is_eq(y, z), S.Nats.has(xs, y), h)

def self(b: Bool, +xs: Nats(), +z: Nat, h: S.Yes(b)) -> S.Yes(S.Nats.has(Ol.Front(b, z, xs), z)):
  match b h:
    case False{} h:
      K.ff(S.Yes(S.Nats.has(Ol.Front(False{}, z, xs), z)), h)
    case True{} _:
      %Equal.sym(Bool, Nat.is_eq(z, z), True{}, K.eq.refl(z)) : S.Yes(Bool.or(_, S.Nats.has(xs, z)))
      {==}

# a lane before n that owes a half is in the list
def had.if(b: Bool, +n: Nat, +m: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +q: {Nat.is_eq(m, n) == b : Bool}, +lt: Gc.Le(1n+m, 1n+n), +ow: S.Yes(So.Owes(bs, two, e, m)), go: @h: Gc.Le(1n+m, n) -> S.Yes(S.Nats.has(So.Owed(n, bs, two, e), So.Record(bs, two, m)))) -> S.Yes(S.Nats.has(So.Owed(1n+n, bs, two, e), So.Record(bs, two, m))):
  match b:
    case True{}:
      %K.eq.nat(m, n, q) : S.Yes(S.Nats.has(So.Owed(1n+_, bs, two, e), So.Record(bs, two, m)))
      self(So.Owes(bs, two, e, m), So.Owed(m, bs, two, e), So.Record(bs, two, m), ow)
    case False{}:
      more(So.Owes(bs, two, e, n), So.Owed(n, bs, two, e), So.Record(bs, two, n), So.Record(bs, two, m), go(Ov.le.drop(m, n, lt, q)))

def had(n: Nat, +m: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +lt: Gc.Le(1n+m, n), +ow: S.Yes(So.Owes(bs, two, e, m))) -> S.Yes(S.Nats.has(So.Owed(n, bs, two, e), So.Record(bs, two, m))):
  match n lt:
    case 0n lt:
      K.ff(S.Yes(S.Nats.has(So.Owed(0n, bs, two, e), So.Record(bs, two, m))), lt)
    case 1n+(+p) +lt:
      had.if(Nat.is_eq(m, p), p, m, bs, two, e, {==}, lt, ow, h => had(p, m, bs, two, e, h, ow))

def unlike(b: Bool, +xs: Nats(), +y: Nat, +z: Nat, +q: {Nat.is_eq(y, z) == b : Bool}, n: No(S.Nats.has(xs, y)), h: S.Yes(S.Nats.has(xs, z))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Ol.no.both(No(True{}), S.Nats.has(xs, y), (%Equal.sym(Nat, y, z, K.eq.nat(y, z, q)) : S.Yes(S.Nats.has(xs, _)); h), n)

def flip(m: Nat, l: Nat, h: No(Nat.is_eq(m, l))) -> No(Nat.is_eq(l, m)):
  match m l h:
    case 0n 0n h:
      h
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+a 1n+b h:
      flip(a, b, h)

# the last one is new in the list
def last(+n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +ow: S.Yes(So.Owes(bs, two, e, n)), o: S.Yes(S.Nats.once(So.Owed(1n+n, bs, two, e)))) -> No(S.Nats.has(So.Owed(n, bs, two, e), So.Record(bs, two, n))):
  Ol.front.no(So.Owed(n, bs, two, e), So.Record(bs, two, n), (%ow : S.Yes(S.Nats.once(Ol.Front(_, So.Record(bs, two, n), So.Owed(n, bs, two, e)))); o))

def Two(+bs: Mm.Buffers, +two: Nat, +l: Nat, +m: Nat) -> Data:
  No(Nat.is_eq(So.Record(bs, two, m), So.Record(bs, two, l)))

def rival.if(b: Bool, c: Bool, +n: Nat, +l: Nat, +m: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +qb: {Nat.is_eq(m, n) == b : Bool}, +qc: {Nat.is_eq(l, n) == c : Bool}, +la: Gc.Le(1n+l, 1n+n), +ma: Gc.Le(1n+m, 1n+n), +ne: No(Nat.is_eq(m, l)), +ol: S.Yes(So.Owes(bs, two, e, l)), +om: S.Yes(So.Owes(bs, two, e, m)), +o: S.Yes(S.Nats.once(So.Owed(1n+n, bs, two, e))),
  go: @a: Gc.Le(1n+l, n) -> @b: Gc.Le(1n+m, n) -> Two(bs, two, l, m)) -> Two(bs, two, l, m):
  match b c:
    case True{} True{}:
      K.ft(Two(bs, two, l, m), Equal.trans(Bool, True{}, Nat.is_eq(m, l), False{}, Equal.sym(Bool, Nat.is_eq(m, l), True{}, (%Equal.sym(Nat, m, n, K.eq.nat(m, n, qb)) : S.Yes(Nat.is_eq(_, l)); (%Equal.sym(Nat, l, n, K.eq.nat(l, n, qc)) : S.Yes(Nat.is_eq(n, _)); K.eq.refl(n)))), ne))
    case True{} False{}:
      +mn = K.eq.nat(m, n, qb)
      +on = {(%mn : S.Yes(So.Owes(bs, two, e, _)); om) : S.Yes(So.Owes(bs, two, e, n))}
      %Equal.sym(Nat, m, n, mn) : Two(bs, two, l, _)
      unlike(Nat.is_eq(So.Record(bs, two, n), So.Record(bs, two, l)), So.Owed(n, bs, two, e), So.Record(bs, two, n), So.Record(bs, two, l), {==}, last(n, bs, two, e, on, o), had(n, l, bs, two, e, Ov.le.drop(l, n, la, qc), ol))
    case False{} True{}:
      +ln = K.eq.nat(l, n, qc)
      +on = {(%ln : S.Yes(So.Owes(bs, two, e, _)); ol) : S.Yes(So.Owes(bs, two, e, n))}
      %Equal.sym(Nat, l, n, ln) : Two(bs, two, _, m)
      flip(So.Record(bs, two, n), So.Record(bs, two, m), unlike(Nat.is_eq(So.Record(bs, two, n), So.Record(bs, two, m)), So.Owed(n, bs, two, e), So.Record(bs, two, n), So.Record(bs, two, m), {==}, last(n, bs, two, e, on, o), had(n, m, bs, two, e, Ov.le.drop(m, n, ma, qb), om)))
    case False{} False{}:
      go(Ov.le.drop(l, n, la, qc), Ov.le.drop(m, n, ma, qb))

# LEMMA: the lanes l and m owe a half of two records
def rival(n: Nat, +l: Nat, +m: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +la: Gc.Le(1n+l, n), +ma: Gc.Le(1n+m, n), +ne: No(Nat.is_eq(m, l)), +ol: S.Yes(So.Owes(bs, two, e, l)), +om: S.Yes(So.Owes(bs, two, e, m)), +o: S.Yes(S.Nats.once(So.Owed(n, bs, two, e)))) -> Two(bs, two, l, m):
  match n la ma o:
    case 0n la _ _:
      K.ff(Two(bs, two, l, m), la)
    case 1n+(+p) +la +ma +o:
      rival.if(Nat.is_eq(m, p), Nat.is_eq(l, p), p, l, m, bs, two, e, {==}, {==}, la, ma, ne, ol, om, o, a => b => rival(p, l, m, bs, two, e, a, b, ne, ol, om, Ol.front.rest(So.Owes(bs, two, e, p), So.Owed(p, bs, two, e), So.Record(bs, two, p), o)))
