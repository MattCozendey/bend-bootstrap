# collector of a lane: Rt.collect in its program
# ==============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sel
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_funs.bend as Fu
import ./gc_does.bend as D
import ./lane_base.bend as Lb
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_whole.bend as W

def Funs() -> Data:
  List<&2, Nt.Fun>

def May() -> Data:
  Maybe<&2, Nt.Fun>

def at.of(fs: Funs(), i: Nat, +y: Rt.Layout, +d: Nt.Fun, e: {Fu.Fun.at(fs, i) == Some{d} : May()}) -> {Fu.Fun.at(Rl.Funs.of(fs, y), i) == Some{Rl.Fun.of(d, y)} : May()}:
  match fs i:
    case Nil{} _:
      K.none.some(Nt.Fun, {None{} == Some{Rl.Fun.of(d, y)} : May()}, d, e)
    case Con{+f, _} 0n:
      Equal.cong(Nt.Fun, May(), x => Some{Rl.Fun.of(x, y)}, f, d, K.some.inj(Nt.Fun, f, d, e))
    case Con{_, rest} 1n+p:
      at.of(rest, p, y, d, e)

def at.with(fs: Funs(), i: Nat, +room: Nt.Fun, +major: Nt.Fun, +d: Nt.Fun, e: {Fu.Fun.at(fs, i) == Some{d} : May()}) -> {Fu.Fun.at(Lb.Funs.with(fs, room, major), i) == Some{Lb.Fun.with(d, room, major)} : May()}:
  match fs i:
    case Nil{} _:
      K.none.some(Nt.Fun, {None{} == Some{Lb.Fun.with(d, room, major)} : May()}, d, e)
    case Con{+f, _} 0n:
      Equal.cong(Nt.Fun, May(), x => Some{Lb.Fun.with(x, room, major)}, f, d, K.some.inj(Nt.Fun, f, d, e))
    case Con{_, rest} 1n+p:
      at.with(rest, p, room, major, d, e)

def In(+y: Rt.Layout, +d: Nt.Fun) -> Nt.Fun:
  Lb.Fun.with(Rl.Fun.of(d, y), Lm.Room.fun(y), M.Major.fun(y))

# the entry i of the old runtime is that of the lane
def entry(+y: Rt.Layout, +i: Nat, +d: Nt.Fun, e: {Fu.Fun.at(Rt.Runtime.funs.of(y), i) == Some{d} : May()}) -> {Fu.Fun.at(W.Funs(y), i) == Some{In(y, d)} : May()}:
  at.with(Rl.Runtime.funs(y), i, Lm.Room.fun(y), M.Major.fun(y), Rl.Fun.of(d, y), Fu.at.left(Rl.Funs.of(Rt.Runtime.funs.of(y), y), i, Rl.Funs.back(41n, 0n), Rl.Fun.of(d, y), at.of(Rt.Runtime.funs.of(y), i, y, d, e)))

def entry.lo(+y: Rt.Layout, +z: Nat, +n: Nat, few: Sp.Le(n, Nu.n24())) -> {Fu.Fun.at(Rt.Runtime.funs.with(y, z), Nat.add(Nu.n42(), n)) == Some{Rt.Fun.collect(n)} : May()}:
  Fu.at.left(Rt.Funs.collect(Nu.n25(), 0n), n, Fu.Funs.last(y, z), Rt.Fun.collect(n),
    (%K.add.zero(n) : {Fu.Fun.at(Rt.Funs.collect(Nu.n25(), 0n), n) == Some{Rt.Fun.collect(_)} : May()}; Fu.at.collect(Nu.n25(), 0n, n, few) : {Fu.Fun.at(Rt.Funs.collect(Nu.n25(), 0n), n) == Some{Rt.Fun.collect(n)} : May()}))

def entry.hi(+y: Rt.Layout, +z: Nat, +m: Nat, lt: Sp.Le(1n+m, Nu.n16())) -> {Fu.Fun.at(Rt.Runtime.funs.with(y, z), Nat.add(Nu.n111(), m)) == Some{Rt.Fun.collect(Nat.add(m, Nu.n25()))} : May()}:
  Fu.at.collect(Nu.n16(), Nu.n25(), m, lt)

# it is the one of lane_code.bend as soon as lanes.bend has the word that says how many frames may be kept
def Collect.fun(+n: Nat) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Sel.Rt.collect(n)}, 2n+n, Rl.Collect.code(n)}

def with.eq(b: Bool, +n: Nat, +y: Rt.Layout, +c: Nt.Ins) -> {Lb.Fun.with(Nt.Fun{Nt.Fn.rt{Sel.Rt.collect.if(b, n)}, 2n+n, c}, Lm.Room.fun(y), M.Major.fun(y)) == Nt.Fun{Nt.Fn.rt{Sel.Rt.collect.if(b, n)}, 2n+n, c} : Nt.Fun}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def of.eq(+n: Nat, +y: Rt.Layout) -> {Rl.Fun.of(Rt.Fun.collect(n), y) == Collect.fun(n) : Nt.Fun}:
  +u = Sel.Rt.collect(n)
  %Equal.sym(Bool, Nat.is_eq(u, u), True{}, K.eq.refl(u)) : {Rl.Fun.collect(_, 2n+n, Rl.Code.of(u, D.Fun.body(Rt.Fun.collect(n)), y), Nt.Fn.rt{u}) == Collect.fun(n) : Nt.Fun}
  {==}

def in.eq(+n: Nat, +y: Rt.Layout) -> {In(y, Rt.Fun.collect(n)) == Collect.fun(n) : Nt.Fun}:
  %Equal.sym(Nt.Fun, Rl.Fun.of(Rt.Fun.collect(n), y), Collect.fun(n), of.eq(n, y)) : {Lb.Fun.with(_, Lm.Room.fun(y), M.Major.fun(y)) == Collect.fun(n) : Nt.Fun}
  with.eq(Nat.is_lt(n, 25n), n, y, Rl.Collect.code(n))

def found.as(+y: Rt.Layout, +fs: Funs(), +new: Sp.Funs.in(W.Funs(y), fs), +i: Nat, +n: Nat, e: {Fu.Fun.at(Rt.Runtime.funs.of(y), i) == Some{Rt.Fun.collect(n)} : May()}) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Collect.fun(n)} : May()}:
  Fu.find(W.Funs(y), i, Collect.fun(n), fs, new, (%in.eq(n, y) : {Fu.Fun.at(W.Funs(y), i) == Some{_} : May()}; entry(y, i, Rt.Fun.collect(n), e)))

def found.at(b: Bool, +y: Rt.Layout, +fs: Funs(), +new: Sp.Funs.in(W.Funs(y), fs), +n: Nat, e: {Nat.is_lt(n, Nu.n25()) == b : Bool}, few: Sp.Le(n, Nu.n40())) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Collect.fun(n)} : May()}:
  match b:
    case True{}:
      found.as(y, fs, new, Nat.add(Nu.n42(), n), n, entry.lo(y, Rt.Sweep.pages(), n, K.lt.le(n, Nu.n25(), e)))
    case False{}:
      +m = Nat.sub(n, Nu.n25())
      +q = K.le.sub(Nu.n25(), n, K.lt.not(n, Nu.n25(), e))
      %Equal.trans(Nat, Nat.add(m, Nu.n25()), Nat.add(Nu.n25(), m), n, K.add.comm(m, Nu.n25()), q) : {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(_)}) == Some{Collect.fun(_)} : May()}
      found.as(y, fs, new, Nat.add(Nu.n111(), m), Nat.add(m, Nu.n25()), entry.hi(y, Rt.Sweep.pages(), m, (%Equal.sym(Nat, Nat.add(Nu.n25(), m), n, q) : Sp.Le(_, Nu.n40()); few)))

# LEMMA: Rt.collect of n words, up to 40, is in the program of a lane
def found(+y: Rt.Layout, +fs: Funs(), +new: Sp.Funs.in(W.Funs(y), fs), +n: Nat, few: Sp.Le(n, Nu.n40())) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Collect.fun(n)} : May()}:
  found.at(Nat.is_lt(n, Nu.n25()), y, fs, new, n, {==}, few)
