# No two lanes owe the same record, and a turn keeps it so
# ========================================================
#
# Sole of ./lanes_sole.bend from one memory u to the next one w. Either no lane changed what it owes (same), or only the lane l did (once): then it owes nothing now, or a record y that nobody owed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_sole.bend as So

def Nats() -> Data:
  List<&2, Nat>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def or.r(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(Bool.or(a, b)):
  match a:
    case False{}:
      h
    case True{}:
      {==}

def or.no.l(a: Bool, +b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a h:
    case False{} _:
      {==}
    case True{} h:
      h

def or.no.r(a: Bool, +b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a h:
    case False{} h:
      h
    case True{} h:
      K.ft(No(b), h)

def not.yes(b: Bool, h: S.Yes(Bool.not(b))) -> No(b):
  match b h:
    case False{} _:
      {==}
    case True{} h:
      K.ff(No(True{}), h)

def past(l: Nat) -> No(Nat.is_le(1n+l, l)):
  match l:
    case 0n:
      {==}
    case 1n++p:
      past(p)

# what the lane m owes is the same in u and w
def Like(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat) -> Data:
  Gc.And({So.Link(w, two, m, G.At.epoch()) == So.Link(u, two, m, G.At.epoch()) : U32}, {So.Link(w, two, m, G.At.echo()) == So.Link(u, two, m, G.At.echo()) : U32})

def like.owes(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, h: Like(u, w, two, m)) -> {So.Owes(w, two, e, m) == So.Owes(u, two, e, m) : Bool}:
  match h:
    case Tuple{a, b}:
      %Equal.sym(U32, So.Link(w, two, m, G.At.epoch()), So.Link(u, two, m, G.At.epoch()), a) : {Bool.and(U32.is_eq(_, e), U32.is_ne(So.Link(w, two, m, G.At.echo()), 0)) == So.Owes(u, two, e, m) : Bool}
      %Equal.sym(U32, So.Link(w, two, m, G.At.echo()), So.Link(u, two, m, G.At.echo()), b) : {Bool.and(U32.is_eq(So.Link(u, two, m, G.At.epoch()), e), U32.is_ne(_, 0)) == So.Owes(u, two, e, m) : Bool}
      {==}

def like.record(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +m: Nat, h: Like(u, w, two, m)) -> {So.Record(w, two, m) == So.Record(u, two, m) : Nat}:
  match h:
    case Tuple{_, b}:
      Equal.cong(U32, Nat, x => U32.to_nat(U32.shrn(U32.sub(x, 8), 3n)), So.Link(w, two, m, G.At.echo()), So.Link(u, two, m, G.At.echo()), b)

# the list with the lane m in front
def Front(b: Bool, +x: Nat, +xs: Nats()) -> Nats():
  Bool.pick(Nats(), b, Con{x, xs}, xs)

# No lane changed
# ---------------

def Alike(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++m:
      Gc.And(Like(u, w, two, m), Alike(m, u, w, two))

def same.owed(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, h: Alike(n, u, w, two)) -> {So.Owed(n, w, two, e) == So.Owed(n, u, two, e) : Nats()}:
  match n h:
    case 0n _:
      {==}
    case 1n++(+m) Tuple{+a, b}:
      %Equal.sym(Bool, So.Owes(w, two, e, m), So.Owes(u, two, e, m), like.owes(u, w, two, e, m, a)) : {Front(_, So.Record(w, two, m), So.Owed(m, w, two, e)) == So.Owed(1n+m, u, two, e) : Nats()}
      %Equal.sym(Nat, So.Record(w, two, m), So.Record(u, two, m), like.record(u, w, two, m, a)) : {Front(So.Owes(u, two, e, m), _, So.Owed(m, w, two, e)) == So.Owed(1n+m, u, two, e) : Nats()}
      %Equal.sym(Nats(), So.Owed(m, w, two, e), So.Owed(m, u, two, e), same.owed(m, u, w, two, e, b)) : {Front(So.Owes(u, two, e, m), So.Record(u, two, m), _) == So.Owed(1n+m, u, two, e) : Nats()}
      {==}

# LEMMA
def same(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, h: Alike(U32.to_nat(G.Lanes()), u, w, two), o: So.Sole(u, two, e)) -> So.Sole(w, two, e):
  %Equal.sym(Nats(), So.Owed(U32.to_nat(G.Lanes()), w, two, e), So.Owed(U32.to_nat(G.Lanes()), u, two, e), same.owed(U32.to_nat(G.Lanes()), u, w, two, e, h)) : S.Yes(S.Nats.once(_))
  o

# Only the lane l changed
# -----------------------

# the lane m: as it was, or it owes nothing now, or it is the lane l and owes y
def Turned(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat, +m: Nat) -> Data:
  Gc.Alt(Like(u, w, two, m), Gc.Alt(No(So.Owes(w, two, e, m)), Gc.And({So.Record(w, two, m) == y : Nat}, {m == l : Nat})))

def Turns(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++m:
      Gc.And(Turned(u, w, two, e, l, y, m), Turns(m, u, w, two, e, l, y))

# what the list w has is in the list u, or it is y and the lane l is before n
def Old(+xs: Nats(), +l: Nat, +y: Nat, +n: Nat, +x: Nat) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(xs, x)), Gc.And({x == y : Nat}, Gc.Le(1n+l, n)))

def old.more(b: Bool, +xs: Nats(), +l: Nat, +y: Nat, +n: Nat, +x: Nat, +z: Nat, h: Old(xs, l, y, n, x)) -> Old(Front(b, z, xs), l, y, 1n+n, x):
  match b h:
    case False{} Inl{a}:
      Inl{a}
    case True{} Inl{a}:
      Inl{or.r(Nat.is_eq(x, z), S.Nats.has(xs, x), a)}
    case False{} Inr{Tuple{a, c}}:
      Inr{(a, K.le.trans(1n+l, n, 1n+n, c, K.le.succ(n, n, K.le.refl(n))))}
    case True{} Inr{Tuple{a, c}}:
      Inr{(a, K.le.trans(1n+l, n, 1n+n, c, K.le.succ(n, n, K.le.refl(n))))}

# the front z is the same in both lists
def old.both(b: Bool, q: Bool, +xs: Nats(), +ys: Nats(), +l: Nat, +y: Nat, +n: Nat, +x: Nat, +z: Nat, +e: {Nat.is_eq(x, z) == q : Bool}, g: S.Yes(S.Nats.has(ys, x)) -> Old(xs, l, y, n, x), h: S.Yes(S.Nats.has(Front(b, z, ys), x))) -> Old(Front(b, z, xs), l, y, 1n+n, x):
  match b q e g h:
    case False{} _ _ g h:
      old.more(False{}, xs, l, y, n, x, z, g(h))
    case True{} True{} +e _ _:
      Inl{(%Equal.sym(Bool, Nat.is_eq(x, z), True{}, e) : S.Yes(Bool.or(_, S.Nats.has(xs, x))); {==})}
    case True{} False{} +e g +h:
      old.more(True{}, xs, l, y, n, x, z, g((%e : S.Yes(Bool.or(_, S.Nats.has(ys, x))); h)))

def old.new(b: Bool, q: Bool, +c: Bool, +xs: Nats(), +ys: Nats(), +l: Nat, +y: Nat, +x: Nat, +z: Nat, +zx: Nat, +f: {z == y : Nat}, +e: {Nat.is_eq(x, z) == q : Bool}, g: S.Yes(S.Nats.has(ys, x)) -> Old(xs, l, y, l, x), h: S.Yes(S.Nats.has(Front(b, z, ys), x))) -> Old(Front(c, zx, xs), l, y, 1n+l, x):
  match b q e g h:
    case False{} _ _ g h:
      old.more(c, xs, l, y, l, x, zx, g(h))
    case True{} True{} +e _ _:
      Inr{(Equal.trans(Nat, x, z, y, K.eq.nat(x, z, e), f), K.le.refl(1n+l))}
    case True{} False{} +e g +h:
      old.more(c, xs, l, y, l, x, zx, g((%e : S.Yes(Bool.or(_, S.Nats.has(ys, x))); h)))

def old.at(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat, +m: Nat, +x: Nat, a: Turned(u, w, two, e, l, y, m), g: S.Yes(S.Nats.has(So.Owed(m, w, two, e), x)) -> Old(So.Owed(m, u, two, e), l, y, m, x), +h: S.Yes(S.Nats.has(So.Owed(1n+m, w, two, e), x))) -> Old(So.Owed(1n+m, u, two, e), l, y, 1n+m, x):
  match a:
    case Inl{+a}:
      +z = So.Record(u, two, m)
      old.both(So.Owes(u, two, e, m), Nat.is_eq(x, z), So.Owed(m, u, two, e), So.Owed(m, w, two, e), l, y, m, x, z, {==}, g,
        (%like.owes(u, w, two, e, m, a) : S.Yes(S.Nats.has(Front(_, z, So.Owed(m, w, two, e)), x)); (%like.record(u, w, two, m, a) : S.Yes(S.Nats.has(Front(So.Owes(w, two, e, m), _, So.Owed(m, w, two, e)), x)); h)))
    case Inr{Inl{a}}:
      old.more(So.Owes(u, two, e, m), So.Owed(m, u, two, e), l, y, m, x, So.Record(u, two, m), g((%a : S.Yes(S.Nats.has(Front(_, So.Record(w, two, m), So.Owed(m, w, two, e)), x)); h)))
    case Inr{Inr{Tuple{a, +b}}}:
      %b : Old(So.Owed(1n+m, u, two, e), _, y, 1n+m, x)
      old.new(So.Owes(w, two, e, m), Nat.is_eq(x, So.Record(w, two, m)), So.Owes(u, two, e, m), So.Owed(m, u, two, e), So.Owed(m, w, two, e), m, y, x, So.Record(w, two, m), So.Record(u, two, m), a, {==}, k => (%Equal.sym(Nat, m, l, b) : Old(So.Owed(m, u, two, e), _, y, m, x); g(k)), h)

def old(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat, +x: Nat, t: Turns(n, u, w, two, e, l, y), h: S.Yes(S.Nats.has(So.Owed(n, w, two, e), x))) -> Old(So.Owed(n, u, two, e), l, y, n, x):
  match n t h:
    case 0n _ h:
      K.ff(Old(Nil{}, l, y, 0n, x), h)
    case 1n++(+m) Tuple{a, b} +h:
      old.at(u, w, two, e, l, y, m, x, a, k => old(m, u, w, two, e, l, y, x, b, k), h)

# nobody owed y, or the lane l is not before n
def New(+xs: Nats(), +l: Nat, +y: Nat, +n: Nat) -> Data:
  Gc.Alt(No(S.Nats.has(xs, y)), Gc.Le(n, l))

def no.both(-X: Type, +b: Bool, a: S.Yes(b), c: No(b)) -> X:
  K.ff(X, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, c), a))

def not.both(-X: Type, +l: Nat, +n: Nat, a: Gc.Le(1n+l, n), b: Gc.Le(n, l)) -> X:
  K.ff(X, Equal.trans(Bool, False{}, Nat.is_le(1n+l, l), True{}, Equal.sym(Bool, Nat.is_le(1n+l, l), False{}, past(l)), K.le.trans(1n+l, n, l, a, b)))

def new.less(b: Bool, +xs: Nats(), +l: Nat, +y: Nat, +n: Nat, +z: Nat, h: New(Front(b, z, xs), l, y, 1n+n)) -> New(xs, l, y, n):
  match b h:
    case False{} Inl{a}:
      Inl{a}
    case True{} Inl{a}:
      Inl{or.no.r(Nat.is_eq(y, z), S.Nats.has(xs, y), a)}
    case False{} Inr{a}:
      Inr{K.le.trans(n, 1n+n, l, K.le.succ(n, n, K.le.refl(n)), a)}
    case True{} Inr{a}:
      Inr{K.le.trans(n, 1n+n, l, K.le.succ(n, n, K.le.refl(n)), a)}

# a list with z in front has no z twice when the rest has none
def front(b: Bool, +xs: Nats(), +z: Nat, n: S.Yes(b) -> No(S.Nats.has(xs, z)), o: S.Yes(S.Nats.once(xs))) -> S.Yes(S.Nats.once(Front(b, z, xs))):
  match b n:
    case False{} _:
      o
    case True{} n:
      K.and.i(Bool.not(S.Nats.has(xs, z)), S.Nats.once(xs), (%Equal.sym(Bool, S.Nats.has(xs, z), False{}, n({==})) : S.Yes(Bool.not(_)); {==}), o)

def front.rest(b: Bool, +xs: Nats(), +z: Nat, o: S.Yes(S.Nats.once(Front(b, z, xs)))) -> S.Yes(S.Nats.once(xs)):
  match b o:
    case False{} o:
      o
    case True{} o:
      K.and.r(Bool.not(S.Nats.has(xs, z)), S.Nats.once(xs), o)

# what makes a Bool false
def no.of(b: Bool, h: S.Yes(b) -> Empty) -> No(b):
  match b h:
    case False{} _:
      {==}
    case True{} h:
      Empty.absurd(No(True{}), h({==}))

def front.no(+xs: Nats(), +z: Nat, o: S.Yes(S.Nats.once(Con{z, xs}))) -> No(S.Nats.has(xs, z)):
  not.yes(S.Nats.has(xs, z), K.and.l(Bool.not(S.Nats.has(xs, z)), S.Nats.once(xs), o))

# the front z stays: it is not y, for nobody owed y
def clash(+xs: Nats(), +l: Nat, +y: Nat, +n: Nat, +z: Nat, h: Old(xs, l, y, n, z), o: S.Yes(S.Nats.once(Con{z, xs})), w: New(Con{z, xs}, l, y, 1n+n)) -> Empty:
  match h w:
    case Inl{a} _:
      no.both(Empty, S.Nats.has(xs, z), a, front.no(xs, z, o))
    case Inr{Tuple{_, c}} Inr{d}:
      not.both(Empty, l, 1n+n, K.le.succ(1n+l, n, c), d)
    case Inr{Tuple{+a, _}} Inl{d}:
      no.both(Empty, Nat.is_eq(y, z), (%Equal.sym(Nat, z, y, a) : S.Yes(Nat.is_eq(y, _)); K.eq.refl(y)), or.no.l(Nat.is_eq(y, z), S.Nats.has(xs, y), d))

# the lane l itself is before 1 + m, so nobody owed y
def new.past(b: Bool, +xs: Nats(), +l: Nat, +y: Nat, +m: Nat, +z: Nat, +f: {m == l : Nat}, h: New(Front(b, z, xs), l, y, 1n+m)) -> No(S.Nats.has(xs, y)):
  match b h:
    case False{} Inl{a}:
      a
    case True{} Inl{a}:
      or.no.r(Nat.is_eq(y, z), S.Nats.has(xs, y), a)
    case _ Inr{a}:
      not.both(No(S.Nats.has(xs, y)), l, 1n+m, (%f : Gc.Le(1n+_, 1n+m); K.le.refl(1n+m)), a)

def late(+xs: Nats(), +l: Nat, +y: Nat, +m: Nat, +b: Bool, +z: Nat, +f: {m == l : Nat}, h: Old(xs, l, y, m, y), n: New(Front(b, z, xs), l, y, 1n+m)) -> Empty:
  match h:
    case Inl{a}:
      no.both(Empty, S.Nats.has(xs, y), a, new.past(b, xs, l, y, m, z, f, n))
    case Inr{Tuple{_, c}}:
      not.both(Empty, l, m, c, (%f : Gc.Le(m, _); K.le.refl(m)))

def once.at(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat, +m: Nat, a: Turned(u, w, two, e, l, y, m), +t: Turns(m, u, w, two, e, l, y), +n: New(So.Owed(1n+m, u, two, e), l, y, 1n+m), +o: S.Yes(S.Nats.once(So.Owed(1n+m, u, two, e))), r: S.Yes(S.Nats.once(So.Owed(m, w, two, e)))) -> S.Yes(S.Nats.once(So.Owed(1n+m, w, two, e))):
  match a:
    case Inl{+a}:
      +z = So.Record(u, two, m)
      +ys = So.Owed(m, w, two, e)
      +xs = So.Owed(m, u, two, e)
      %Equal.sym(Bool, So.Owes(w, two, e, m), So.Owes(u, two, e, m), like.owes(u, w, two, e, m, a)) : S.Yes(S.Nats.once(Front(_, So.Record(w, two, m), ys)))
      %Equal.sym(Nat, So.Record(w, two, m), z, like.record(u, w, two, m, a)) : S.Yes(S.Nats.once(Front(So.Owes(u, two, e, m), _, ys)))
      front(So.Owes(u, two, e, m), ys, z, +b => no.of(S.Nats.has(ys, z), k => clash(xs, l, y, m, z, old(m, u, w, two, e, l, y, z, t, k),
        (%b : S.Yes(S.Nats.once(Front(_, z, xs))); o), (%b : New(Front(_, z, xs), l, y, 1n+m); n))), r)
    case Inr{Inl{a}}:
      %Equal.sym(Bool, So.Owes(w, two, e, m), False{}, a) : S.Yes(S.Nats.once(Front(_, So.Record(w, two, m), So.Owed(m, w, two, e))))
      r
    case Inr{Inr{Tuple{+a, +b}}}:
      +ys = So.Owed(m, w, two, e)
      +xs = So.Owed(m, u, two, e)
      %Equal.sym(Nat, So.Record(w, two, m), y, a) : S.Yes(S.Nats.once(Front(So.Owes(w, two, e, m), _, ys)))
      front(So.Owes(w, two, e, m), ys, y, _ => no.of(S.Nats.has(ys, y), k => late(xs, l, y, m, So.Owes(u, two, e, m), So.Record(u, two, m), b, old(m, u, w, two, e, l, y, y, t, k), n)), r)

def once.of(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat, t: Turns(n, u, w, two, e, l, y), +f: New(So.Owed(n, u, two, e), l, y, n), +o: S.Yes(S.Nats.once(So.Owed(n, u, two, e)))) -> S.Yes(S.Nats.once(So.Owed(n, w, two, e))):
  match n t f o:
    case 0n _ _ _:
      {==}
    case 1n++(+m) Tuple{a, +b} +f +o:
      +xs = So.Owed(m, u, two, e)
      once.at(u, w, two, e, l, y, m, a, b, f, o, once.of(m, u, w, two, e, l, y, b, new.less(So.Owes(u, two, e, m), xs, l, y, m, So.Record(u, two, m), f), front.rest(So.Owes(u, two, e, m), xs, So.Record(u, two, m), o)))

# LEMMA
def once(+u: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +y: Nat, t: Turns(U32.to_nat(G.Lanes()), u, w, two, e, l, y), f: New(So.Owed(U32.to_nat(G.Lanes()), u, two, e), l, y, U32.to_nat(G.Lanes())), o: So.Sole(u, two, e)) -> So.Sole(w, two, e):
  once.of(U32.to_nat(G.Lanes()), u, w, two, e, l, y, t, f, o)
