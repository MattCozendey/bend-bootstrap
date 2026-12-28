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
import ../../../Shared/proofs/u32.bend as U321

# Atoms
# -----

def loc.is(a: Fl.Atom, +n: Nat, h: Q.T(Rc.Atom.is_loc(a, n))) -> {a == Fl.Atom.loc{n} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, i => Fl.Atom.loc{i}, j, n, K.eq.nat(j, n, h))
    case Fl.Atom.imm{+v}:
      K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{n} : Fl.Atom}, h)

def one.is(a: Fl.Atom, h: Q.T(Rc.Atom.is_one(a))) -> {a == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}:
  match a:
    case Fl.Atom.loc{+j}:
      K.ff({Fl.Atom.loc{j} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.lab{+a0}}:
      K.ff({Fl.Atom.imm{Fl.Val.lab{a0}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.rfl{}}:
      K.ff({Fl.Atom.imm{Fl.Val.rfl{}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.opq{}}:
      K.ff({Fl.Atom.imm{Fl.Val.opq{}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.tup{+a0, +a1, +a2}}:
      K.ff({Fl.Atom.imm{Fl.Val.tup{a0, a1, a2}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.ctor{+a0, +a1}}:
      K.ff({Fl.Atom.imm{Fl.Val.ctor{a0, a1}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nat{+a0}}:
      K.ff({Fl.Atom.imm{Fl.Val.nat{a0}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.u32{+a0}}:
      Equal.cong(U32, Fl.Atom, x => Fl.Atom.imm{Fl.Val.u32{x}}, a0, 1, U321.u32.eq(a0, 1, h))
    case Fl.Atom.imm{Fl.Val.word{+a0, +a1}}:
      K.ff({Fl.Atom.imm{Fl.Val.word{a0, a1}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.odd{+a0}}:
      K.ff({Fl.Atom.imm{Fl.Val.odd{a0}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.fun{+a0, +a1}}:
      K.ff({Fl.Atom.imm{Fl.Val.fun{a0, a1}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.exp{+a0, +a1}}:
      K.ff({Fl.Atom.imm{Fl.Val.exp{a0, a1}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.nil{}}:
      K.ff({Fl.Atom.imm{Fl.Val.nil{}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)
    case Fl.Atom.imm{Fl.Val.con{+a0, +a1}}:
      K.ff({Fl.Atom.imm{Fl.Val.con{a0, a1}} == Fl.Atom.imm{Sa.Num(1)} : Fl.Atom}, h)

# the level l, when it is there
def At(l: Maybe<&2, Nat>, +e: Fl.Val, +x: Fl.Val) -> Data:
  match l:
    case Some{+j}:
      Sa.Is(e, Fl.Atom.loc{j}, x)
    case None{}:
      Unit

def level.has(l: Maybe<&2, Nat>, +a: Fl.Atom, +e: Fl.Val, +x: Fl.Val, i: At(l, e, x), h: Q.T(Rc.Level.has(l, a))) -> Sa.Is(e, a, x):
  match l:
    case Some{+j}:
      %Equal.sym(Fl.Atom, a, Fl.Atom.loc{j}, loc.is(a, j, h)) : Sa.Is(e, _, x)
      i
    case None{}:
      K.ff(Sa.Is(e, a, x), h)

def sub.at(s: Maybe<&2, Nat>, +e: Fl.Val, +N: U32, h: Sa.Sub(s, e, N)) -> At(s, e, Sa.Num(Sa.Less1(N))):
  match s:
    case Some{+j}:
      h
    case None{}:
      Unit{}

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

def sub.if(z: Bool, +l: Nat, +s: Maybe<&2, Nat>, +e: Fl.Val, +N: U32, a: @t: Q.T(z) -> Sa.Is(e, Fl.Atom.loc{l}, Sa.Num(Sa.Less1(N))), b: Sa.Sub(s, e, N)) -> Sa.Sub(Rc.Level.or(z, l, s), e, N):
  match z:
    case True{}:
      a({==})
    case False{}:
      b

def and.if(z: Bool, +l: Nat, +i: Maybe<&2, Nat>, +e: Fl.Val, +X: Fl.Val, +N: U32, a: @t: Q.T(z) -> Sa.And(Some{l}, e, X, N), b: Sa.And(i, e, X, N)) -> Sa.And(Rc.Level.or(z, l, i), e, X, N):
  match z:
    case True{}:
      a({==})
    case False{}:
      b

# the value x is at the next level
def top(+e: Fl.Val, +x: Fl.Val, +l: Nat, +w: Fl.Val, +h: {Fl.Val.length(e) == l : Nat}, q: {x == w : Fl.Val}) -> Sa.Is(Fl.Val.snoc(e, x), Fl.Atom.loc{l}, w):
  %q : {Fl.Val.at(Fl.Val.snoc(e, x), l) == Some{_} : E.Mv()}
  G.at.level(e, x, l, h)

def sub.val(+e: Fl.Val, +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +N: U32, +x: Fl.Val, +hn: Sa.Is(e, Fl.Atom.loc{n}, Sa.Num(N)), +r: {Fl.Op.run(Fl.Op.prim{Nt.Prim.u32_sub{}, a, b}, e) == Some{x} : E.Mv()}, +t: Q.T(Rc.Sub.is(n, a, b))) -> {x == Sa.Num(Sa.Less1(N)) : Fl.Val}:
  Equal.sym(Fl.Val, Sa.Num(Sa.Less1(N)), x, K.some.inj(Fl.Val, Sa.Num(Sa.Less1(N)), x, val2(e, Nt.Prim.u32_sub{}, a, b, Sa.Num(N), Sa.Num(1), x,
    (%Equal.sym(Fl.Atom, a, Fl.Atom.loc{n}, loc.is(a, n, K.and.l(Rc.Atom.is_loc(a, n), Rc.Atom.is_one(b), t))) : Sa.Is(e, _, Sa.Num(N)); hn),
    (%Equal.sym(Fl.Atom, b, Fl.Atom.imm{Sa.Num(1)}, one.is(b, K.and.r(Rc.Atom.is_loc(a, n), Rc.Atom.is_one(b), t))) : Sa.Is(e, _, Sa.Num(1)); {==}), r)))

def and.num(X: Fl.Val, +e: Fl.Val, +l: Nat, +N: U32, +x: Fl.Val, +h: {Fl.Val.length(e) == l : Nat}, +r: {Fl.Prim.run(Nt.Prim.u32_and{}, X, Sa.Num(Sa.Less1(N))) == Some{x} : E.Mv()}) -> Sa.And(Some{l}, Fl.Val.snoc(e, x), X, N):
  match X:
    case Fl.Val.lab{+a0}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.lab{a0}, N), x, r)
    case Fl.Val.rfl{}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.rfl{}, N), x, r)
    case Fl.Val.opq{}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.opq{}, N), x, r)
    case Fl.Val.tup{+a0, +a1, +a2}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.tup{a0, a1, a2}, N), x, r)
    case Fl.Val.ctor{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.ctor{a0, a1}, N), x, r)
    case Fl.Val.nat{+a0}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.nat{a0}, N), x, r)
    case Fl.Val.u32{+a0}:
      (a0, ({==}, top(e, x, l, Sa.Num(Sa.Ix(a0, N)), h, Equal.sym(Fl.Val, Sa.Num(Sa.Ix(a0, N)), x, K.some.inj(Fl.Val, Sa.Num(Sa.Ix(a0, N)), x, r)))))
    case Fl.Val.word{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.word{a0, a1}, N), x, r)
    case Fl.Val.odd{+a0}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.odd{a0}, N), x, r)
    case Fl.Val.fun{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.fun{a0, a1}, N), x, r)
    case Fl.Val.exp{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.exp{a0, a1}, N), x, r)
    case Fl.Val.nil{}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.nil{}, N), x, r)
    case Fl.Val.con{+a0, +a1}:
      K.none.some(Fl.Val, Sa.And(Some{l}, Fl.Val.snoc(e, x), Fl.Val.con{a0, a1}, N), x, r)

def sub.next(o: Fl.Op, +e: Fl.Val, +n: Nat, +s: Maybe<&2, Nat>, +l: Nat, +N: U32, +x: Fl.Val, +h: {Fl.Val.length(e) == l : Nat}, +hn: Sa.Is(e, Fl.Atom.loc{n}, Sa.Num(N)), hs: Sa.Sub(s, e, N), r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}) -> Sa.Sub(Rc.Wrap.sub(n, s, l, o), Fl.Val.snoc(e, x), N):
  match o:
    case Fl.Op.tup{+q0, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.con{+a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.whole{+x0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.ctor{+k0, +l0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.fun{+f0, +l0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.exp{+f0, +l0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_add{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_sub{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_mul{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_double{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_pred{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_div{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.nat_mod{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_add{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_sub{}, +a0, +b0}:
      sub.if(Rc.Sub.is(n, a0, b0), l, s, Fl.Val.snoc(e, x), N, +t => top(e, x, l, Sa.Num(Sa.Less1(N)), h, sub.val(e, n, a0, b0, N, x, hn, r, t)), sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs))
    case Fl.Op.prim{Nt.Prim.u32_mul{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_div{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_mod{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_and{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_or{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_xor{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_not{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_inc{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_shl{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_shr{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_shln{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_shrn{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_to_nat{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_count{_}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_from_nat{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_fit{_}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.word_u32{_}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.word_nat{_}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.u32_word{}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.word_tail{_}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.prim{Nt.Prim.f32{_}, +a0, +b0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0}:
      sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs)

def and.next(o: Fl.Op, +ls: Rc.Levels(), +e: Fl.Val, +g: Fl.Val, +X: Fl.Val, +a: Fl.Atom, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +N: U32, +x: Fl.Val, +il: Kn.Levs(ls, e, 0n, g), +ha: Sa.Is(g, a, X), +h: {Fl.Val.length(e) == l : Nat}, +hs: Sa.Sub(s, e, N), hi: Sa.And(i, e, X, N), +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}) -> Sa.And(Rc.Wrap.and(s, a, ls, i, l, o), Fl.Val.snoc(e, x), X, N):
  match o:
    case Fl.Op.tup{+q0, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.con{+a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.whole{+x0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.ctor{+k0, +l0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.fun{+f0, +l0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.exp{+f0, +l0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_add{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_sub{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_mul{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_double{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_pred{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_div{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.nat_mod{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_add{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_sub{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_mul{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_div{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_mod{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_and{}, +a0, +b0}:
      and.if(Rc.Atom.is(ls, a0, a) && Rc.Level.has(s, b0), l, i, Fl.Val.snoc(e, x), X, N, +t => and.num(X, e, l, N, x, h, val2(e, Nt.Prim.u32_and{}, a0, b0, X, Sa.Num(Sa.Less1(N)), x, Kn.both.back(a0, a, e, g, X, Kn.atom(ls, a0, a, e, g, il, K.and.l(Rc.Atom.is(ls, a0, a), Rc.Level.has(s, b0), t)), ha), level.has(s, b0, e, Sa.Num(Sa.Less1(N)), sub.at(s, e, N, hs), K.and.r(Rc.Atom.is(ls, a0, a), Rc.Level.has(s, b0), t)), r)), and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi))
    case Fl.Op.prim{Nt.Prim.u32_or{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_xor{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_not{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_inc{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_shl{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_shr{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_shln{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_shrn{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_to_nat{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_count{_}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_from_nat{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_fit{_}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.word_u32{_}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.word_nat{_}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.u32_word{}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.word_tail{_}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.prim{Nt.Prim.f32{_}, +a0, +b0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)
    case Fl.Op.pick{+r0, +a0, +b0, +x0, +y0}:
      and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi)

# what the walk knows after the operation
def old.next(q: Sa.Vals4, +o: Fl.Op, +ls: Rc.Levels(), +v: Maybe<&2, Fl.Atom>, +a: Fl.Atom, +xa: Fl.Atom, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +e: Fl.Val, +g: Fl.Val, +x: Fl.Val, +il: Kn.Levs(ls, e, 0n, g), nw: Sa.New(q, v, a, xa, g), od: Sa.Old(q, n, s, i, l, e), +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}) ->
  Sa.Old(q, n, Rc.Wrap.sub(n, s, l, o), Rc.Wrap.and(s, xa, ls, i, l, o), 1n+l, Fl.Val.snoc(e, x)):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match nw od:
        case Tuple{_, Tuple{hx, _}} Tuple{+hl, Tuple{+hn, Tuple{+hs, hi}}}:
          (G.len.level(e, x, l, hl), (E.ext.at(e, Fl.Val.snoc(e, x), n, Sa.Num(N), E.ext.snoc(e, x), hn), (sub.next(o, e, n, s, l, N, x, hl, hn, hs, r), and.next(o, ls, e, g, X, xa, s, i, l, N, x, il, hx, hl, hs, hi, r))))

# the same after any other value
def old.ext(q: Sa.Vals4, +n: Nat, +s: Maybe<&2, Nat>, +i: Maybe<&2, Nat>, +l: Nat, +e: Fl.Val, +x: Fl.Val, od: Sa.Old(q, n, s, i, l, e)) -> Sa.Old(q, n, s, i, 1n+l, Fl.Val.snoc(e, x)):
  match q:
    case Sa.Vals4{+A, +N, +X, +V}:
      match od:
        case Tuple{+hl, Tuple{+hn, Tuple{+hs, hi}}}:
          (G.len.level(e, x, l, hl), (E.ext.at(e, Fl.Val.snoc(e, x), n, Sa.Num(N), E.ext.snoc(e, x), hn), (sub.ext(s, e, Fl.Val.snoc(e, x), N, E.ext.snoc(e, x), hs), and.ext(i, e, Fl.Val.snoc(e, x), X, N, E.ext.snoc(e, x), hi))))
