# A count of steps by the bits of the count is that many steps
# ============================================================

import Base
import ../shared.bend as Sd
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./word.bend as W

# n steps of f, one after the other; a step that gives None ends them
def iter(~S: Data, ~f: S -> Maybe<&2, S>, n: Nat, s: Maybe<&2, S>) -> Maybe<&2, S>:
  match n:
    case 0n:
      s
    case 1n+p:
      iter(~S, ~f, p, Maybe.bind(&2, S, S, s, x => f(x)))

def iter.none(~S: Data, ~f: S -> Maybe<&2, S>, n: Nat) -> {iter(~S, ~f, n, None{}) == None{} : Maybe<&2, S>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      iter.none(~S, ~f, p)

def iter.add(~S: Data, ~f: S -> Maybe<&2, S>, a: Nat, +b: Nat, +s: Maybe<&2, S>) -> {iter(~S, ~f, Nat.add(a, b), s) == iter(~S, ~f, b, iter(~S, ~f, a, s)) : Maybe<&2, S>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      iter.add(~S, ~f, p, b, Maybe.bind(&2, S, S, s, x => f(x)))

def zero.of(+q: Nat, +n: Word(q), h: {Sd.Word.is_zero(q, n) == True{} : Bool}) -> {N.to(q, n) == 0n : Nat}:
  %Equal.sym(Word(q), n, Word.zero(q), W.eq.word(q, n, Word.zero(q), W.is_eq.cmp(Word.cmp(q, n, Word.zero(q)), h))) : {N.to(q, _) == 0n : Nat}
  N.to.zero(q)

def bit(~S: Data, ~f: S -> Maybe<&2, S>, b: Bool, +t: Nat, +x: S) -> {iter(~S, ~f, Nat.double(t), Sd.Word.times.bit(~S, ~f, b, x)) == iter(~S, ~f, Q.bit(b, t), Some{x}) : Maybe<&2, S>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def go(~S: Data, ~f: S -> Maybe<&2, S>, q: Nat, n: Word(q), z: Bool, s: Maybe<&2, S>, +h: {Sd.Word.is_zero(q, n) == z : Bool}) -> {Sd.Word.times.go(~S, ~f, q, n, z, s) == iter(~S, ~f, N.to(q, n), s) : Maybe<&2, S>}:
  match q n:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      match z s:
        case True{} +s0:
          %Equal.sym(Nat, N.to(1n+p, WCon{b, t}), 0n, zero.of(1n+p, WCon{b, t}, h)) : {s0 == iter(~S, ~f, _, s0) : Maybe<&2, S>}
          {==}
        case False{} None{}:
          Equal.sym(Maybe<&2, S>, iter(~S, ~f, N.to(1n+p, WCon{b, t}), None{}), None{}, iter.none(~S, ~f, N.to(1n+p, WCon{b, t})))
        case False{} Some{+x}:
          +k = N.to(p, t)
          +zt = Sd.Word.is_zero(p, t)
          +a = Sd.Word.times.bit(~S, ~f, b, x)
          %Equal.sym(Maybe<&2, S>, Sd.Word.times.go(~S, ~f, p, t, zt, a), iter(~S, ~f, k, a), go(~S, ~f, p, t, zt, a, {==})) : {Sd.Word.times.go(~S, ~f, p, t, zt, _) == iter(~S, ~f, N.to(1n+p, WCon{b, t}), Some{x}) : Maybe<&2, S>}
          %Equal.sym(Maybe<&2, S>, Sd.Word.times.go(~S, ~f, p, t, zt, iter(~S, ~f, k, a)), iter(~S, ~f, k, iter(~S, ~f, k, a)), go(~S, ~f, p, t, zt, iter(~S, ~f, k, a), {==})) : {_ == iter(~S, ~f, N.to(1n+p, WCon{b, t}), Some{x}) : Maybe<&2, S>}
          %iter.add(~S, ~f, k, k, a) : {_ == iter(~S, ~f, N.to(1n+p, WCon{b, t}), Some{x}) : Maybe<&2, S>}
          %Q.twice(k) : {iter(~S, ~f, _, a) == iter(~S, ~f, N.to(1n+p, WCon{b, t}), Some{x}) : Maybe<&2, S>}
          %Equal.sym(Nat, N.to(1n+p, WCon{b, t}), Q.bit(b, k), Q.to.bit(p, b, t)) : {iter(~S, ~f, Nat.double(k), a) == iter(~S, ~f, _, Some{x}) : Maybe<&2, S>}
          bit(~S, ~f, b, k, x)

# LEMMA: Word.times steps as often as the number of its word says
def times(~S: Data, ~f: S -> Maybe<&2, S>, +q: Nat, +n: Word(q), +s: Maybe<&2, S>) -> {Sd.Word.times(~S, ~f, q, n, s) == iter(~S, ~f, N.to(q, n), s) : Maybe<&2, S>}:
  go(~S, ~f, q, n, Sd.Word.is_zero(q, n), s, {==})
