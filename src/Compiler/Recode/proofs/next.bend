# recode: an operation of the old code after the size of the array
# ===============================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ../impl.bend as Rc
import ./know.bend as Kn
import ./eq.bend as Q
import ./state.bend as Sa
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/numop.bend as Q1

# Atoms
# -----

def loc.is(a: Fl.Atom, +n: Nat, h: K.Yes(Rc.Atom.is_loc(a, n))) -> {a == Fl.Atom.loc{n} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, i => Fl.Atom.loc{i}, j, n, K.eq.nat(j, n, h))
    case Fl.Atom.imm{_}:
      K.ff({a == Fl.Atom.loc{n} : Fl.Atom}, h)

def one.is(a: Fl.Atom, h: K.Yes(Rc.Atom.is_one(a))) -> {a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{_}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.lab{_}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{_, _}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+a0}}:
      Equal.cong(U32, Fl.Atom, x => Fl.Atom.imm{Fl.Val.u32{x}}, a0, 1, Q1.eq.of(a0, 1, h))
    case Fl.Atom.imm{Fl.Val.word{_, _}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.odd{_}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.fun{_, _}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.exp{_, _}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.con{_, _}}:
      K.ff({a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)

# the level l, when it is there
def At(l: Maybe<&2, Nat>, +e: Fl.Val, +x: Fl.Val) -> Data:
  match l:
    case Some{+j}:
      Sa.Is(e, Fl.Atom.loc{j}, x)
    case None{}:
      Unit

def level.has(l: Maybe<&2, Nat>, +a: Fl.Atom, +e: Fl.Val, +x: Fl.Val, i: At(l, e, x), h: K.Yes(Rc.Level.has(l, a))) -> Sa.Is(e, a, x):
  match l:
    case Some{+j}:
      %Equal.sym(Fl.Atom, a, Fl.Atom.loc{j}, loc.is(a, j, h)) : Sa.Is(e, _, x)
      i
    case None{}:
      K.ff(Sa.Is(e, a, x), h)

def sub.ext(s: Maybe<&2, Nat>, +e: Fl.Val, +e2: Fl.Val, +N: U32, x: E.Ext(e, e2), h: Sa.Sub(s, e, N)) -> Sa.Sub(s, e2, N):
  match s:
    case Some{+j}:
      E.ext.at(e, e2, j, Sa.Num(Sa.Less1(N)), x, h)
    case None{}:
      Unit{}

def and.ext(i: Maybe<&2, Nat>, +e: Fl.Val, +e2: Fl.Val, +X: Fl.Val, +N: U32, x: E.Ext(e, e2), h: Sa.And(i, e, X, N)) -> Sa.And(i, e2, X, N):
  match i:
    case Some{+j}:
      match h:
        case Tuple{+y, Tuple{q, r}}:
          (y, (q, E.ext.at(e, e2, j, Sa.Num(Sa.Ix(y, N)), x, r)))
    case None{}:
      Unit{}

# Operations
# ----------

def val2(+e: Fl.Val, +p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +v: Fl.Val, +w: Fl.Val, +x: Fl.Val, +ha: Sa.Is(e, a, v), +hb: Sa.Is(e, b, w), r: {Fl.Op.run(Fl.Op.prim{p, a, b}, e) == Some{x} : E.Mv()}) -> {Fl.Prim.run(p, v, w) == Some{x} : E.Mv()}:
  %hb : {Maybe.bind(&2, Fl.Val, Fl.Val, Some{v}, v0 => Maybe.bind(&2, Fl.Val, Fl.Val, _, w0 => Fl.Prim.run(p, v0, w0))) == Some{x} : E.Mv()}
  %ha : {Maybe.bind(&2, Fl.Val, Fl.Val, _, v0 => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(e, b), w0 => Fl.Prim.run(p, v0, w0))) == Some{x} : E.Mv()}
  r

# the value x is at the next level
def top(+e: Fl.Val, +x: Fl.Val, +l: Nat, +w: Fl.Val, +h: {Fl.Val.length(e) == l : Nat}, q: {x == w : Fl.Val}) -> Sa.Is(Fl.Val.snoc(e, x), Fl.Atom.loc{l}, w):
  %q : {Fl.Val.at(Fl.Val.snoc(e, x), l) == Some{_} : E.Mv()}
  G.at.level(e, x, l, h)

def and.num(X: Fl.Val, +e: Fl.Val, +l: Nat, +N: U32, +x: Fl.Val, +h: {Fl.Val.length(e) == l : Nat}, +r: {Fl.Prim.run(Nt.Prim.u32_and{}, X, Sa.Num(Sa.Less1(N))) == Some{x} : E.Mv()}) -> Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N):
  match X:
    case Fl.Val.lab{+a0}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.rfl{}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.opq{}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.tup{+a0, +a1, +a2}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.ctor{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.nat{+a0}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.u32{+a0}:
      (a0, ({==}, top(e, x, l, Sa.Num(Sa.Ix(a0, N)), h, Equal.sym(Fl.Val, Sa.Num(Sa.Ix(a0, N)), x, K.some.inj(Fl.Val, Sa.Num(Sa.Ix(a0, N)), x, r)))))
    case Fl.Val.word{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.odd{+a0}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.fun{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.exp{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.nil{}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)
    case Fl.Val.con{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N), x, r)

# what the walk knows after the operation
def old.next(q: Sa.Vals4, +o: Fl.Op, +ls: Rc.Levels(), +v: Maybe<&2, Fl.Atom>, +a: Fl.Atom, +xa: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +e: Fl.Val, +g: Fl.Val, +x: Fl.Val, +il: Kn.Levs(ls, e, 0n, g), nw: Sa.New(q, v, a, xa, g), od: Sa.Old(q, n, s, i, l, e), +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}) ->
  Sa.Old(q, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, xa, ls, i, l, o), 1n+l, Fl.Val.snoc(e, x)):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match nw od:
        case Tuple{_, Tuple{hx, _}} Tuple{+hl, Tuple{+hn, Tuple{+hs, hi}}}:
          +t5 = Sa.Num(Sa.Less1(N))
          +t4 = E.ext.snoc(e, x)
          +t3 = Fl.Val.snoc(e, x)
          +t1 = sub.ext(s, e, t3, N, t4, hs)
          (G.len.level(e, x, l, hl), (E.ext.at(e, t3, n, Sa.Num(N), t4, hn), ({\{Fl.Op.tup: _ => _ => _ => r2 => t1; \{Fl.Op.con: _ => _ => r2 => t1; \{Fl.Op.whole: _ => r2 => t1; \{Fl.Op.ctor: _ => _ => r2 => t1; \{Fl.Op.fun: _ => _ => r2 => t1; \{Fl.Op.exp: _ => _ => r2 => t1; \{Fl.Op.prim: \{Nt.Prim.nat_add: _ => _ => r2 => t1; \{Nt.Prim.nat_sub: _ => _ => r2 => t1; \{Nt.Prim.nat_mul: _ => _ => r2 => t1; \{Nt.Prim.nat_double: _ => _ => r2 => t1; \{Nt.Prim.nat_pred: _ => _ => r2 => t1; \{Nt.Prim.nat_div: _ => _ => r2 => t1; \{Nt.Prim.nat_mod: _ => _ => r2 => t1; \{Nt.Prim.u32_add: _ => _ => r2 => t1; \{Nt.Prim.u32_sub: +a0 => +b0 => r2 => By.bool(Rc.Sub.is(n, a0, b0), z => @a2: (@t: K.Yes(z) -> Sa.Is(t3, Fl.Atom.loc{l}, t5)) -> Sa.Sub(Rc.Level.or(z, l, s), t3, N), a2 => a2({==}), a2 => t1)(+t => top(e, x, l, t5, hl, Equal.sym(Fl.Val, t5, x, K.some.inj(Fl.Val, t5, x, val2(e, Nt.Prim.u32_sub{}, a0, b0, Sa.Num(N), Sa.Num(1), x, (%Equal.sym(Fl.Atom, a0, Fl.Atom.loc{n}, loc.is(a0, n, K.and.l(Rc.Atom.is_loc(a0, n), Rc.Atom.is_one(b0), t))) : Sa.Is(e, _, Sa.Num(N)); hn), (%Equal.sym(Fl.Atom, b0, Fl.Atom.imm{Sa.Num(1)}, one.is(b0, K.and.r(Rc.Atom.is_loc(a0, n), Rc.Atom.is_one(b0), t))) : Sa.Is(e, _, Sa.Num(1)); {==}), r2))))); \{Nt.Prim.u32_mul: _ => _ => r2 => t1; \{Nt.Prim.u32_div: _ => _ => r2 => t1; \{Nt.Prim.u32_mod: _ => _ => r2 => t1; \{Nt.Prim.u32_and: _ => _ => r2 => t1; \{Nt.Prim.u32_or: _ => _ => r2 => t1; \{Nt.Prim.u32_xor: _ => _ => r2 => t1; \{Nt.Prim.u32_not: _ => _ => r2 => t1; \{Nt.Prim.u32_inc: _ => _ => r2 => t1; \{Nt.Prim.u32_shl: _ => _ => r2 => t1; \{Nt.Prim.u32_shr: _ => _ => r2 => t1; \{Nt.Prim.u32_shln: _ => _ => r2 => t1; \{Nt.Prim.u32_shrn: _ => _ => r2 => t1; \{Nt.Prim.u32_to_nat: _ => _ => r2 => t1; \{Nt.Prim.u32_count: _ => _ => _ => r2 => t1; \{Nt.Prim.u32_from_nat: _ => _ => r2 => t1; \{Nt.Prim.u32_fit: _ => _ => _ => r2 => t1; \{Nt.Prim.word_u32: _ => _ => _ => r2 => t1; \{Nt.Prim.word_nat: _ => _ => _ => r2 => t1; \{Nt.Prim.u32_word: _ => _ => r2 => t1; \{Nt.Prim.word_tail: _ => _ => _ => r2 => t1; \{Nt.Prim.f32: _ => _ => _ => r2 => t1; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; \{Fl.Op.pick: _ => _ => _ => _ => _ => r2 => t1; \{}}}}}}}}} : @o2: Fl.Op -> @r2: {Fl.Op.run(o2, e) == Some{x} : E.Mv()} -> Sa.Sub(Rc.Wrap.sub(n, s, l, o2), t3, N)}(o, r), {\{Fl.Op.tup: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Fl.Op.con: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Fl.Op.whole: _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Fl.Op.ctor: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Fl.Op.fun: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Fl.Op.exp: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Fl.Op.prim: \{Nt.Prim.nat_add: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.nat_sub: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.nat_mul: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.nat_double: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.nat_pred: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.nat_div: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.nat_mod: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_add: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_sub: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_mul: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_div: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_mod: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_and: +a02 => +b02 => r3 => (+t6 = Rc.Atom.is(ls, a02, xa); By.bool(t6 && Rc.Level.has(s, b02), z2 => @a22: (@t2: K.Yes(z2) -> Sa.And(Some{l}, t3, X, N)) -> Sa.And(Rc.Level.or(z2, l, i), t3, X, N), a22 => a22({==}), a22 => and.ext(i, e, t3, X, N, t4, hi))(+t2 => and.num(X, e, l, N, x, hl, val2(e, Nt.Prim.u32_and{}, a02, b02, X, t5, x, Kn.both.back(a02, xa, e, g, X, Kn.atom(ls, a02, xa, e, g, il, K.and.l(t6, Rc.Level.has(s, b02), t2)), hx), level.has(s, b02, e, t5, By.maybe(Nat, s, s2 => @h2: Sa.Sub(s2, e, N) -> At(s2, e, t5), h2 => Unit{}, _ => h2 => h2)(hs), K.and.r(t6, Rc.Level.has(s, b02), t2)), r3)))); \{Nt.Prim.u32_or: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_xor: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_not: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_inc: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_shl: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_shr: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_shln: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_shrn: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_to_nat: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_count: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_from_nat: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_fit: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.word_u32: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.word_nat: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.u32_word: _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.word_tail: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{Nt.Prim.f32: _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; \{Fl.Op.pick: _ => _ => _ => _ => _ => r3 => and.ext(i, e, t3, X, N, t4, hi); \{}}}}}}}}} : @o3: Fl.Op -> @+r3: {Fl.Op.run(o3, e) == Some{x} : E.Mv()} -> Sa.And(Rc.Wrap.and(s, xa, ls, i, l, o3), t3, X, N)}(o, r))))

# the same after any other value
def old.ext(q: Sa.Vals4, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +e: Fl.Val, +x: Fl.Val, od: Sa.Old(q, n, s, i, l, e)) -> Sa.Old(q, n, s, i, 1n+l, Fl.Val.snoc(e, x)):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match od:
        case Tuple{+hl, Tuple{+hn, Tuple{+hs, hi}}}:
          (G.len.level(e, x, l, hl), (E.ext.at(e, Fl.Val.snoc(e, x), n, Sa.Num(N), E.ext.snoc(e, x), hn), (sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs), and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi))))
