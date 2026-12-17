# SigOk for the case tree (treeG5): Cg.sig.go's result at a node, as a Bool on the
# node's pending scrutinees (n) and unconsumed params (ps), and its root lemma.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Machine/shared.bend as K
import ../Machine/header/spec.bend as Hs
import ../Machine/heap/spec.bend as Hp
import ../Machine/canon/impl.bend as CP
import ./impl.bend as Cg
import ./spec.bend as CgS
import ./proof.bend as Prf
import ./sem_spec.bend as SS

# =============================================================================
# 1. The node predicate
# =============================================================================

# every path ends in an Efq on a scrutinee (Cg.sig.go gives any)
def tg5.Ef(t: Bk.Term, +n: Nat) -> Bool:
  match t n:
    case Bk.Term.Lam{+q, +b} 0n:
      (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))) && tg5.Ef(b, 0n)
    case Bk.Term.Lam{+q, b} 1n+s:
      El.Quan.live(q) && tg5.Ef(b, s)
    case Bk.Term.Prj{b} 0n:
      tg5.Ef(b, 2n)
    case Bk.Term.Prj{b} 1n+s:
      tg5.Ef(b, 2n+s)
    case Bk.Term.Mat{_, _, _} 0n:
      False{}
    case Bk.Term.Mat{_, h, m} 1n+s:
      tg5.Ef(h, s) && tg5.Ef(m, 1n+s)
    case Bk.Term.Efq{} 0n:
      False{}
    case Bk.Term.Efq{} 1n+_:
      True{}
    case Bk.Term.App{+aq, +f, Bk.Term.Var{_}} _:
      Cg.Cg.app_takes(f) && El.Quan.live(aq) && tg5.Ef(f, 1n+n)
    case _ _:
      False{}

def tg5.Sg.leaf(+n: Nat, ps: List<&2, El.Arg>) -> Bool:
  match ps:
    case Nil{}:
      Nat.is_eq(n, 0n)
    case Con{_, _}:
      False{}

# t, with n scrutinees pending and ps the unconsumed params, follows Cg.sig.go's result
def tg5.Sg1(t: Bk.Term, +n: Nat, +ps: List<&2, El.Arg>) -> Bool:
  match t n:
    case Bk.Term.Lam{+q, +b} 0n:
      match ps:
        case Nil{}:
          False{}
        case Con{El.Arg{q2, _}, rest}:
          El.Quan.lives_as(q, q2) && (El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n))) &&
            (tg5.Ef(b, 0n) || tg5.Sg1(b, 0n, rest))
    case Bk.Term.Lam{+q, +b} 1n+s:
      El.Quan.live(q) && (tg5.Ef(b, s) || tg5.Sg1(b, s, ps))
    case Bk.Term.Prj{+b} 0n:
      match ps:
        case Nil{}:
          False{}
        case Con{El.Arg{q2, _}, rest}:
          El.Quan.live(q2) && (tg5.Ef(b, 2n) || tg5.Sg1(b, 2n, rest))
    case Bk.Term.Prj{+b} 1n+s:
      tg5.Ef(b, 2n+s) || tg5.Sg1(b, 2n+s, ps)
    case Bk.Term.Mat{_, _, _} 0n:
      False{}
    case Bk.Term.Mat{_, +h, +m} 1n+s:
      (tg5.Ef(h, s) || tg5.Sg1(h, s, ps)) && (tg5.Ef(m, 1n+s) || tg5.Sg1(m, 1n+s, ps))
    case Bk.Term.Efq{} 0n:
      False{}
    case Bk.Term.Efq{} 1n+_:
      True{}
    case Bk.Term.App{aq, +f, Bk.Term.Var{_}} _:
      Bool.pick(Bool, Cg.Cg.app_takes(f), El.Quan.live(aq) && (tg5.Ef(f, 1n+n) || tg5.Sg1(f, 1n+n, ps)), tg5.Sg.leaf(n, ps))
    case _ _:
      tg5.Sg.leaf(n, ps)

def tg5.Sg(+t: Bk.Term, +n: Nat, +ps: List<&2, El.Arg>) -> Bool:
  tg5.Ef(t, n) || tg5.Sg1(t, n, ps)

# =============================================================================
# 2. Results of Cg.sig.go
# =============================================================================

def tg5.isany(r: Cg.Cg.SigRes) -> Bool:
  match r:
    case Cg.Cg.SigRes.any{}:
      True{}
    case _:
      False{}

def tg5.isok(r: Cg.Cg.SigRes, +a: Nat, +q: U32) -> Bool:
  match r:
    case Cg.Cg.SigRes.ok{+a2, +q2}:
      Nat.is_eq(a2, a) && U32.is_eq(q2, q)
    case _:
      False{}

def tg5.good(r: Cg.Cg.SigRes, +a: Nat, +q: U32) -> Bool:
  match r:
    case Cg.Cg.SigRes.any{}:
      True{}
    case Cg.Cg.SigRes.ok{+a2, +q2}:
      Nat.is_eq(a2, a) && U32.is_eq(q2, q)
    case Cg.Cg.SigRes.bad{}:
      False{}

def tg5.pk(c: Bool, +x: Cg.Cg.SigRes, +y: Cg.Cg.SigRes, -P: Cg.Cg.SigRes -> Bool, -G: Type,
  +h: {P(Bool.pick(Cg.Cg.SigRes, c, x, y)) == True{} : Bool},
  kt: @+e: {c == True{} : Bool} -> @+hx: {P(x) == True{} : Bool} -> G,
  kf: @+e: {c == False{} : Bool} -> @+hy: {P(y) == True{} : Bool} -> G) -> G:
  match c:
    case True{}:
      kt({==}, h)
    case False{}:
      kf({==}, h)

def tg5.good_split(r: Cg.Cg.SigRes, +a: Nat, +q: U32, -G: Type, +h: {tg5.good(r, a, q) == True{} : Bool},
  ka: @+h1: {tg5.isany(r) == True{} : Bool} -> G,
  ko: @+h1: {tg5.isok(r, a, q) == True{} : Bool} -> G) -> G:
  match r:
    case Cg.Cg.SigRes.any{}:
      ka({==})
    case Cg.Cg.SigRes.ok{+a2, +q2}:
      ko(h)
    case Cg.Cg.SigRes.bad{}:
      K.bool.ff(G, h)

def tg5.ok_good(r: Cg.Cg.SigRes, +a: Nat, +q: U32, +h: {tg5.isok(r, a, q) == True{} : Bool}) -> {tg5.good(r, a, q) == True{} : Bool}:
  match r:
    case Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.any{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a2, +q2}:
      h
    case Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)

def tg5.nat_eq_ok(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.bool.ff({0n == b : Nat}, h)
    case 1n+_ 0n:
      K.bool.ff({a == 0n : Nat}, h)
    case 1n+p 1n+r:
      Equal.cong(Nat, Nat, z => 1n+z, p, r, tg5.nat_eq_ok(p, r, h))

def tg5.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{wa} U32{wb}:
      Equal.cong(Word(32n), U32, z => U32{z}, wa, wb, CP.canon.word.cmp.ok(32n, wa, wb, h))

def tg5.eq_le(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.bool.ff({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 1n+p 1n+r:
      tg5.eq_le(p, r, h)

def tg5.le_pred(a: Nat, b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.bool.ff({Nat.is_le(a, 0n) == True{} : Bool}, h)
    case 1n+p 1n+r:
      tg5.le_pred(p, r, h)

def tg5.add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), tg5.add_succ(p, b))

# np = ar and np + (1+k) = ar cannot both hold
def tg5.lc(np: Nat, +k: Nat, ar: Nat, -G: Type, +h1: {Nat.is_eq(np, ar) == True{} : Bool},
  +h2: {Nat.is_eq(Nat.add(np, 1n+k), ar) == True{} : Bool}) -> G:
  match np ar:
    case 0n 0n:
      K.bool.ff(G, h2)
    case 0n 1n+_:
      K.bool.ff(G, h1)
    case 1n+_ 0n:
      K.bool.ff(G, h1)
    case 1n+p 1n+r:
      tg5.lc(p, k, r, G, h1, h2)

# 1+np <= ar and np + 0 = ar cannot both hold
def tg5.lc2(np: Nat, ar: Nat, -G: Type, +h1: {Nat.is_le(1n+np, ar) == True{} : Bool},
  +h2: {Nat.is_eq(Nat.add(np, 0n), ar) == True{} : Bool}) -> G:
  match np ar:
    case 0n 0n:
      K.bool.ff(G, h1)
    case 0n 1n+_:
      K.bool.ff(G, h2)
    case 1n+_ 0n:
      K.bool.ff(G, h2)
    case 1n+p 1n+r:
      tg5.lc2(p, r, G, h1, h2)

def tg5.lt4(np: Nat, +k: Nat, ar: Nat, +h: {Nat.is_eq(Nat.add(np, 1n+k), ar) == True{} : Bool},
  +har: {Nat.is_le(ar, 4n) == True{} : Bool}) -> {Nat.is_lt(np, 4n) == True{} : Bool}:
  match np:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      match ar:
        case 0n:
          K.bool.ff({Nat.is_lt(4n, 4n) == True{} : Bool}, h)
        case 1n:
          K.bool.ff({Nat.is_lt(4n, 4n) == True{} : Bool}, h)
        case 2n:
          K.bool.ff({Nat.is_lt(4n, 4n) == True{} : Bool}, h)
        case 3n:
          K.bool.ff({Nat.is_lt(4n, 4n) == True{} : Bool}, h)
        case 4n:
          K.bool.ff({Nat.is_lt(4n, 4n) == True{} : Bool}, h)
        case 5n+_:
          K.bool.ff({Nat.is_lt(4n, 4n) == True{} : Bool}, har)
    case 5n+p:
      match ar:
        case 0n:
          K.bool.ff({Nat.is_lt(5n+p, 4n) == True{} : Bool}, h)
        case 1n:
          K.bool.ff({Nat.is_lt(5n+p, 4n) == True{} : Bool}, h)
        case 2n:
          K.bool.ff({Nat.is_lt(5n+p, 4n) == True{} : Bool}, h)
        case 3n:
          K.bool.ff({Nat.is_lt(5n+p, 4n) == True{} : Bool}, h)
        case 4n:
          K.bool.ff({Nat.is_lt(5n+p, 4n) == True{} : Bool}, h)
        case 5n+_:
          K.bool.ff({Nat.is_lt(5n+p, 4n) == True{} : Bool}, har)

def tg5.nand(a: Bool, b: Bool, +h: {Bool.not(a) && b == False{} : Bool}) -> {a || Bool.not(b) == True{} : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.bool.tf({False{} || Bool.not(True{}) == True{} : Bool}, h)
def tg5.jany_l(x: Cg.Cg.SigRes, y: Cg.Cg.SigRes, +h: {tg5.isany(Cg.Cg.sig.join(x, y)) == True{} : Bool}) -> {tg5.isany(x) == True{} : Bool}:
  match x y:
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.any{}:
      {==}
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.any{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.any{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.bad{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.bad{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.bad{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a1, q1}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a1, q1}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.ok{+a2, +q2}:
      tg5.pk(Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), Cg.Cg.SigRes.ok{a1, q1}, Cg.Cg.SigRes.bad{}, r => tg5.isany(r), {tg5.isany(Cg.Cg.SigRes.ok{a1, q1}) == True{} : Bool}, h, +e => +hx => hx, +e => +hy => K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a1, q1}) == True{} : Bool}, hy))

def tg5.jany_r(x: Cg.Cg.SigRes, y: Cg.Cg.SigRes, +h: {tg5.isany(Cg.Cg.sig.join(x, y)) == True{} : Bool}) -> {tg5.isany(y) == True{} : Bool}:
  match x y:
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.any{}:
      {==}
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.bad{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a2, q2}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.any{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.bad{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a2, q2}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.any{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.isany(Cg.Cg.SigRes.bad{}) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.ok{+a2, +q2}:
      tg5.pk(Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), Cg.Cg.SigRes.ok{a1, q1}, Cg.Cg.SigRes.bad{}, r => tg5.isany(r), {tg5.isany(Cg.Cg.SigRes.ok{a2, q2}) == True{} : Bool}, h, +e => +hx => K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a2, q2}) == True{} : Bool}, hx), +e => +hy => K.bool.ff({tg5.isany(Cg.Cg.SigRes.ok{a2, q2}) == True{} : Bool}, hy))

def tg5.jok(x: Cg.Cg.SigRes, y: Cg.Cg.SigRes, +a: Nat, +q: U32, -G: Type, +h: {tg5.isok(Cg.Cg.sig.join(x, y), a, q) == True{} : Bool},
  kx: @+hx: {tg5.isok(x, a, q) == True{} : Bool} -> G, ky: @+hy: {tg5.isok(y, a, q) == True{} : Bool} -> G) -> G:
  match x y:
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.any{}:
      K.bool.ff(G, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.bad{}:
      K.bool.ff(G, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.ok{+a2, +q2}:
      ky(h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.any{}:
      K.bool.ff(G, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.bad{}:
      K.bool.ff(G, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff(G, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.any{}:
      kx(h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.bad{}:
      K.bool.ff(G, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.ok{+a2, +q2}:
      tg5.pk(Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), Cg.Cg.SigRes.ok{a1, q1}, Cg.Cg.SigRes.bad{}, r => tg5.isok(r, a, q), G, h, +e => +hx => kx(hx), +e => +hy => K.bool.ff(G, hy))

def tg5.jgood_l(x: Cg.Cg.SigRes, y: Cg.Cg.SigRes, +a: Nat, +q: U32, +h: {tg5.isok(Cg.Cg.sig.join(x, y), a, q) == True{} : Bool}) ->
  {tg5.good(x, a, q) == True{} : Bool}:
  match x y:
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.any{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.any{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.ok{+a2, +q2}:
      {==}
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.any{}:
      h
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.ok{a1, q1}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.ok{+a2, +q2}:
      tg5.pk(Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), Cg.Cg.SigRes.ok{a1, q1}, Cg.Cg.SigRes.bad{}, r => tg5.isok(r, a, q), {tg5.good(Cg.Cg.SigRes.ok{a1, q1}, a, q) == True{} : Bool}, h, +e => +hx => hx, +e => +hy => K.bool.ff({tg5.good(Cg.Cg.SigRes.ok{a1, q1}, a, q) == True{} : Bool}, hy))

def tg5.jgood_r.ok(+a1: Nat, +q1: U32, +a2: Nat, +q2: U32, +a: Nat, +q: U32,
  +e: {Nat.is_eq(a1, a2) && U32.is_eq(q1, q2) == True{} : Bool},
  +hx: {Nat.is_eq(a1, a) && U32.is_eq(q1, q) == True{} : Bool}) -> {Nat.is_eq(a2, a) && U32.is_eq(q2, q) == True{} : Bool}:
  +ea = tg5.nat_eq_ok(a1, a2, K.bool.and_l(Nat.is_eq(a1, a2), U32.is_eq(q1, q2), e))
  +eq = tg5.u32_eq_ok(q1, q2, K.bool.and_r(Nat.is_eq(a1, a2), U32.is_eq(q1, q2), e))
  %ea : {Nat.is_eq(_, a) && U32.is_eq(q2, q) == True{} : Bool}
  %eq : {Nat.is_eq(a1, a) && U32.is_eq(_, q) == True{} : Bool}
  hx

def tg5.jgood_r(x: Cg.Cg.SigRes, y: Cg.Cg.SigRes, +a: Nat, +q: U32, +h: {tg5.isok(Cg.Cg.sig.join(x, y), a, q) == True{} : Bool}) ->
  {tg5.good(y, a, q) == True{} : Bool}:
  match x y:
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.any{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.any{} Cg.Cg.SigRes.ok{+a2, +q2}:
      h
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.any{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.any{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.bad{} Cg.Cg.SigRes.ok{+a2, +q2}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.ok{a2, q2}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.any{}:
      {==}
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.bad{}:
      K.bool.ff({tg5.good(Cg.Cg.SigRes.bad{}, a, q) == True{} : Bool}, h)
    case Cg.Cg.SigRes.ok{+a1, +q1} Cg.Cg.SigRes.ok{+a2, +q2}:
      tg5.pk(Nat.is_eq(a1, a2) && U32.is_eq(q1, q2), Cg.Cg.SigRes.ok{a1, q1}, Cg.Cg.SigRes.bad{}, r => tg5.isok(r, a, q), {tg5.good(Cg.Cg.SigRes.ok{a2, q2}, a, q) == True{} : Bool}, h, +e => +hx => tg5.jgood_r.ok(a1, q1, a2, q2, a, q, e, hx), +e => +hy => K.bool.ff({tg5.good(Cg.Cg.SigRes.ok{a2, q2}, a, q) == True{} : Bool}, hy))

# =============================================================================
# 3. Bits of the mask
# =============================================================================

def tg5.shln0(n: Nat) -> {U32.shln(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, U32.shln(0, p), 0, tg5.shln0(p)) : {U32.shl(_) == 0 : U32}
      {==}

def tg5.shrn0(n: Nat) -> {U32.shrn(0, n) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(U32, U32.shrn(0, p), 0, tg5.shrn0(p)) : {U32.shr(_) == 0 : U32}
      {==}

# the bit that a consumed param adds has none of M's bits, when M has none from np
def tg5.bv_and(l: Bool, +np: Nat, +M: U32, +hM: {U32.shrn(M, np) == 0 : U32}) ->
  {U32.and(Bool.pick(U32, l, U32.shln(1, np), 0), M) == 0 : U32}:
  match l:
    case True{}:
      %Equal.sym(U32, U32.and(U32.shln(1, np), M), U32.shln(U32.and(1, U32.shrn(M, np)), np), Hs.mask.and_shl(1, np, M)) : {_ == 0 : U32}
      %Equal.sym(U32, U32.shrn(M, np), 0, hM) : {U32.shln(U32.and(1, _), np) == 0 : U32}
      tg5.shln0(np)
    case False{}:
      Hs.mask.zero_and(M)

# the bit at np of the added bit
def tg5.bv_bit(l: Bool, np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}) ->
  {U32.and(U32.shrn(Bool.pick(U32, l, U32.shln(1, np), 0), np), 1) == Bool.pick(U32, l, 1, 0) : U32}:
  match l:
    case True{}:
      match np:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n:
          {==}
        case 3n:
          {==}
        case 4n:
          K.bool.ff({U32.and(U32.shrn(U32.shln(1, np), np), 1) == 1 : U32}, hnp)
        case 5n+_:
          K.bool.ff({U32.and(U32.shrn(U32.shln(1, np), np), 1) == 1 : U32}, hnp)
    case False{}:
      %Equal.sym(U32, U32.shrn(0, np), 0, tg5.shrn0(np)) : {U32.and(_, 1) == 0 : U32}
      {==}

def tg5.bv_hi(l: Bool, np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}) ->
  {U32.shr(U32.shrn(Bool.pick(U32, l, U32.shln(1, np), 0), np)) == 0 : U32}:
  match l:
    case True{}:
      match np:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n:
          {==}
        case 3n:
          {==}
        case 4n:
          K.bool.ff({U32.shr(U32.shrn(U32.shln(1, np), np)) == 0 : U32}, hnp)
        case 5n+_:
          K.bool.ff({U32.shr(U32.shrn(U32.shln(1, np), np)) == 0 : U32}, hnp)
    case False{}:
      %Equal.sym(U32, U32.shrn(0, np), 0, tg5.shrn0(np)) : {U32.shr(_) == 0 : U32}
      {==}

# shrn(shln(1, np), np) is 1 below bit 4
def tg5.s1(np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}) -> {U32.shrn(U32.shln(1, np), np) == 1 : U32}:
  match np:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      K.bool.ff({U32.shrn(U32.shln(1, np), np) == 1 : U32}, hnp)
    case 5n+_:
      K.bool.ff({U32.shrn(U32.shln(1, np), np) == 1 : U32}, hnp)

def tg5.s1_hi(np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}) -> {U32.shrn(U32.shln(1, np), 1n+np) == 0 : U32}:
  match np:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      K.bool.ff({U32.shrn(U32.shln(1, np), 1n+np) == 0 : U32}, hnp)
    case 5n+_:
      K.bool.ff({U32.shrn(U32.shln(1, np), 1n+np) == 0 : U32}, hnp)

# bit np of the mask after the param is added
def tg5.bitq(+qp: U32, +l: Bool, +np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}, +hq: {U32.shrn(qp, np) == 0 : U32}) ->
  {U32.and(U32.shrn(U32.or(qp, Bool.pick(U32, l, U32.shln(1, np), 0)), np), 1) == Bool.pick(U32, l, 1, 0) : U32}:
  +bv = Bool.pick(U32, l, U32.shln(1, np), 0)
  %Equal.sym(U32, U32.shrn(U32.or(qp, bv), np), U32.or(U32.shrn(qp, np), U32.shrn(bv, np)), Hs.mask.shr_or(qp, bv, np)) : {U32.and(_, 1) == Bool.pick(U32, l, 1, 0) : U32}
  %Equal.sym(U32, U32.shrn(qp, np), 0, hq) : {U32.and(U32.or(_, U32.shrn(bv, np)), 1) == Bool.pick(U32, l, 1, 0) : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(bv, np)), U32.shrn(bv, np), Hs.mask.zero_or(U32.shrn(bv, np))) : {U32.and(_, 1) == Bool.pick(U32, l, 1, 0) : U32}
  tg5.bv_bit(l, np, hnp)

# the mask keeps no bit from 1+np after the param is added
def tg5.hq_step(+qp: U32, +l: Bool, +np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}, +hq: {U32.shrn(qp, np) == 0 : U32}) ->
  {U32.shrn(U32.or(qp, Bool.pick(U32, l, U32.shln(1, np), 0)), 1n+np) == 0 : U32}:
  +bv = Bool.pick(U32, l, U32.shln(1, np), 0)
  %Equal.sym(U32, U32.shrn(U32.or(qp, bv), np), U32.or(U32.shrn(qp, np), U32.shrn(bv, np)), Hs.mask.shr_or(qp, bv, np)) : {U32.shr(_) == 0 : U32}
  %Equal.sym(U32, U32.shrn(qp, np), 0, hq) : {U32.shr(U32.or(_, U32.shrn(bv, np))) == 0 : U32}
  %Equal.sym(U32, U32.or(0, U32.shrn(bv, np)), U32.shrn(bv, np), Hs.mask.zero_or(U32.shrn(bv, np))) : {U32.shr(_) == 0 : U32}
  tg5.bv_hi(l, np, hnp)

# bit np of u, through the one-bit mask
def tg5.bit_via(+u: U32, +np: Nat, +hnp: {Nat.is_lt(np, 4n) == True{} : Bool}) ->
  {U32.and(U32.shrn(u, np), 1) == U32.shrn(U32.and(u, U32.shln(1, np)), np) : U32}:
  +B = U32.shln(1, np)
  %Equal.sym(U32, U32.shrn(U32.and(u, B), np), U32.and(U32.shrn(u, np), U32.shrn(B, np)), Hs.mask.shr_and(u, B, np)) : {U32.and(U32.shrn(u, np), 1) == _ : U32}
  %Equal.sym(U32, U32.shrn(B, np), 1, tg5.s1(np, hnp)) : {U32.and(U32.shrn(u, np), 1) == U32.and(U32.shrn(u, np), _) : U32}
  {==}

# a mask with no bits from np: adding the param's bit does not change it
def tg5.or_bv(+qp: U32, +l: Bool, +np: Nat, +M: U32, +hM: {U32.shrn(M, np) == 0 : U32}) ->
  {U32.and(U32.or(qp, Bool.pick(U32, l, U32.shln(1, np), 0)), M) == U32.and(qp, M) : U32}:
  +bv = Bool.pick(U32, l, U32.shln(1, np), 0)
  %Equal.sym(U32, U32.and(U32.or(qp, bv), M), U32.or(U32.and(qp, M), U32.and(bv, M)), Hs.mask.and_or(qp, bv, M)) : {_ == U32.and(qp, M) : U32}
  %Equal.sym(U32, U32.and(bv, M), 0, tg5.bv_and(l, np, M, hM)) : {U32.or(U32.and(qp, M), _) == U32.and(qp, M) : U32}
  Hs.mask.or_zero(U32.and(qp, M))

def tg5.hM_step(+M: U32, +np: Nat, +hM: {U32.shrn(M, np) == 0 : U32}) -> {U32.shrn(M, 1n+np) == 0 : U32}:
  %Equal.sym(U32, U32.shrn(M, np), 0, hM) : {U32.shr(_) == 0 : U32}
  {==}

def tg5.leaf_nany(+n: Nat, +np: Nat, +qp: U32, -G: Type, +h: {tg5.isany(Cg.Cg.sig.leaf(n, np, qp)) == True{} : Bool}) -> G:
  tg5.pk(Nat.is_eq(n, 0n) && Nat.is_ge(np, 1n) && Nat.is_ge(4n, np), Cg.Cg.SigRes.ok{np, qp}, Cg.Cg.SigRes.bad{}, r => tg5.isany(r), G, h,
    +e => +hx => K.bool.ff(G, hx), +e => +hy => K.bool.ff(G, hy))

# =============================================================================
# 4. Induction over the term
# =============================================================================

# go gives any: every path ends in an Efq on a scrutinee
def tg5.ef_of(t: Bk.Term, +n: Nat, +np: Nat, +qp: U32, +h: {tg5.isany(Cg.Cg.sig.go(t, n, np, qp)) == True{} : Bool}) ->
  {tg5.Ef(t, n) == True{} : Bool}:
  match t:
    case Bk.Term.Lam{+q, +b}:
      match n:
        case 0n:
          tg5.pk(Bool.not(El.Quan.live(q)) && Cg.Cg.free_in(b, 0n), Cg.Cg.SigRes.bad{}, Cg.Cg.sig.go(b, 0n, 1n+np, U32.or(qp, Bool.pick(U32, El.Quan.live(q), U32.shln(1, np), 0))),
            r => tg5.isany(r), {tg5.Ef(Bk.Term.Lam{q, b}, 0n) == True{} : Bool}, h,
            +e => +hx => K.bool.ff({tg5.Ef(Bk.Term.Lam{q, b}, 0n) == True{} : Bool}, hx),
            +e => +hy => K.bool.and_i(El.Quan.live(q) || Bool.not(Cg.Cg.free_in(b, 0n)), tg5.Ef(b, 0n),
              tg5.nand(El.Quan.live(q), Cg.Cg.free_in(b, 0n), e),
              tg5.ef_of(b, 0n, 1n+np, U32.or(qp, Bool.pick(U32, El.Quan.live(q), U32.shln(1, np), 0)), hy)))
        case 1n+s:
          tg5.pk(El.Quan.live(q), Cg.Cg.sig.go(b, s, np, qp), Cg.Cg.SigRes.bad{},
            r => tg5.isany(r), {tg5.Ef(Bk.Term.Lam{q, b}, 1n+s) == True{} : Bool}, h,
            +e => +hx => K.bool.and_i(El.Quan.live(q), tg5.Ef(b, s), e, tg5.ef_of(b, s, np, qp, hx)),
            +e => +hy => K.bool.ff({tg5.Ef(Bk.Term.Lam{q, b}, 1n+s) == True{} : Bool}, hy))
    case Bk.Term.Prj{+b}:
      match n:
        case 0n:
          tg5.ef_of(b, 2n, 1n+np, U32.or(qp, U32.shln(1, np)), h)
        case 1n+s:
          tg5.ef_of(b, 2n+s, np, qp, h)
    case Bk.Term.Mat{+k, +h0, +m0}:
      match n:
        case 0n:
          K.bool.ff({tg5.Ef(Bk.Term.Mat{k, h0, m0}, 0n) == True{} : Bool}, h)
        case 1n+s:
          K.bool.and_i(tg5.Ef(h0, s), tg5.Ef(m0, 1n+s),
            tg5.ef_of(h0, s, np, qp, tg5.jany_l(Cg.Cg.sig.go(h0, s, np, qp), Cg.Cg.sig.go(m0, 1n+s, np, qp), h)),
            tg5.ef_of(m0, 1n+s, np, qp, tg5.jany_r(Cg.Cg.sig.go(h0, s, np, qp), Cg.Cg.sig.go(m0, 1n+s, np, qp), h)))
    case Bk.Term.Efq{}:
      match n:
        case 0n:
          K.bool.ff({tg5.Ef(Bk.Term.Efq{}, 0n) == True{} : Bool}, h)
        case 1n+_:
          {==}
    case Bk.Term.App{+aq, +f, +x}:
      match x:
        case Bk.Term.Var{+vi}:
          tg5.pk(Cg.Cg.app_takes(f), Bool.pick(Cg.Cg.SigRes, El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{}), Cg.Cg.sig.leaf(n, np, qp),
            r => tg5.isany(r), {tg5.Ef(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, n) == True{} : Bool}, h,
            +e => +hx => tg5.pk(El.Quan.live(aq), Cg.Cg.sig.go(f, 1n+n, np, qp), Cg.Cg.SigRes.bad{},
              r => tg5.isany(r), {tg5.Ef(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, n) == True{} : Bool}, hx,
              +e2 => +hx2 =>
                %Equal.sym(Bool, Cg.Cg.app_takes(f), True{}, e) : {_ && El.Quan.live(aq) && tg5.Ef(f, 1n+n) == True{} : Bool}
                %Equal.sym(Bool, El.Quan.live(aq), True{}, e2) : {True{} && _ && tg5.Ef(f, 1n+n) == True{} : Bool}
                tg5.ef_of(f, 1n+n, np, qp, hx2),
              +e2 => +hy2 => K.bool.ff({tg5.Ef(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, n) == True{} : Bool}, hy2)),
            +e => +hy => tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, Bk.Term.Var{vi}}, n) == True{} : Bool}, hy))
        case Bk.Term.Ref{_}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Ann{_, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Let{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Typ{_}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Min{_, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.All{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Lam{_, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.App{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Sig{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Tup{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Prj{_}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Enu{_}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Lab{_}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Mat{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Efq{}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Eql{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Rfl{}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
        case Bk.Term.Rwt{_, _, _}:
          tg5.leaf_nany(n, np, qp, {tg5.Ef(Bk.Term.App{aq, f, x}, n) == True{} : Bool}, h)
    case Bk.Term.Var{_}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Ref{_}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Ann{_, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Let{_, _, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Typ{_}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Min{_, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.All{_, _, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Sig{_, _, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Tup{_, _, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Enu{_}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Lab{_}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Eql{_, _, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Rfl{}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
    case Bk.Term.Rwt{_, _, _}:
      tg5.leaf_nany(n, np, qp, {tg5.Ef(t, n) == True{} : Bool}, h)
