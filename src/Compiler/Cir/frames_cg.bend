# Frames of the compiled module
# =============================
#
# The module that Compiler.module.cg makes of Cg.compile(ds) fits the table
# cg.tb of the frames that its calls need (frames.bend): alloc and the
# cell's functions need 1 or 2 frames, run Compiler.depth(), the machine's
# helpers Cg.frames.helper's, cg_dispatch 1 + Cg.frames(), and each compiled
# def the frames that Codegen found for it (Cg.frames.def).

import Base
import ../../Wasm/i32/impl.bend as Wa
import ../need_big.bend as N
import ./simulation_numbers.bend as Z
import ./module_round_trip.bend as M
import ./instrs_round_trip.bend as I
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Codegen/impl.bend as Cg
import ../impl.bend as C
import ./frames.bend as Fr
import ./frames_code.bend as FC
import ../Codegen/size.bend as CSz
import ../Codegen/spec.bend as CgS
import ../../Book/impl.bend as Bk

# Tables
# ------

# the table's frames at the Nat index i; none past it
def tb.get(tb: List<&2, Nat>, i: Nat) -> Nat:
  match tb i:
    case Nil{} _:
      0n
    case Con{n, _} 0n:
      n
    case Con{_, rest} 1n+j:
      tb.get(rest, j)

# the table of the compiled module, of the frames fl of its compiled defs, the
# oldest first: from cg_dispatch on, from the machine's helpers on, and whole
def cg.tb.d(fl: List<&2, Nat>) -> List<&2, Nat>:
  Con{1n+Cg.Cg.frames(), fl}

def cg.tb.h(fl: List<&2, Nat>) -> List<&2, Nat>:
  Con{Cg.Cg.frames.helper(0n), Con{Cg.Cg.frames.helper(1n), Con{Cg.Cg.frames.helper(2n), Con{Cg.Cg.frames.helper(3n),
    Con{Cg.Cg.frames.helper(4n), Con{Cg.Cg.frames.helper(5n), Con{Cg.Cg.frames.helper(6n), cg.tb.d(fl)}}}}}}}

def cg.tb(fl: List<&2, Nat>) -> List<&2, Nat>:
  Con{1n, Con{C.Compiler.depth(), Con{1n, Con{2n, Con{1n, cg.tb.h(fl)}}}}}

# each frames of the list is at most b
def all.le(ns: List<&2, Nat>, +b: Nat) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{n, rest}:
      Nat.is_le(n, b) && all.le(rest, b)

def tb.at.get.if(z: Bool, +n: Nat, +rest: List<&2, Nat>, +t: U32, ez: {z == False{} : Bool}) ->
  {Fr.tb.at.if(z, n, u => Fr.tb.at(rest, U32.sub(t, 1))) == Fr.tb.at(rest, U32.sub(t, 1)) : Nat}:
  match z:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({n == Fr.tb.at(rest, U32.sub(t, 1)) : Nat}, N.true_ne_false(ez))

# the table's frames at the U32 of i, when i <= M, are those at i
def tb.at.get(tb: List<&2, Nat>, +i: Nat, +M: U32, +h: N.Le(i, U32.to_nat(M))) ->
  {Fr.tb.at(tb, U32.from_nat(i)) == tb.get(tb, i) : Nat}:
  match tb:
    case Nil{}:
      match i:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case Con{+n, +rest}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          +hp = N.weaken(p, U32.to_nat(M), h)
          +ep = M.tofrom(p, M, hp)
          +h2 = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(M),
            Equal.cong(Nat, Nat, v => 1n+v, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
          +hz = M.nz(U32.from_nat(p), M, h2)
          %Equal.sym(Nat, Fr.tb.at.if(U32.is_zero(U32.inc(U32.from_nat(p))), n, u => Fr.tb.at(rest, U32.sub(U32.inc(U32.from_nat(p)), 1))),
            Fr.tb.at(rest, U32.sub(U32.inc(U32.from_nat(p)), 1)), tb.at.get.if(U32.is_zero(U32.inc(U32.from_nat(p))), n, rest, U32.inc(U32.from_nat(p)), hz)) :
            {_ == tb.get(rest, p) : Nat}
          %I.U32.inc_dec(U32.from_nat(p)) : {Fr.tb.at(rest, _) == tb.get(rest, p) : Nat}
          tb.at.get(rest, p, M, hp)

def tb.at.le.if(z: Bool, +n: Nat, +rest: List<&2, Nat>, +t: U32, +b: Nat, hn: N.Le(n, b),
  ih: N.Le(Fr.tb.at(rest, U32.sub(t, 1)), b)) ->
  N.Le(Fr.tb.at.if(z, n, u => Fr.tb.at(rest, U32.sub(t, 1))), b):
  match z:
    case True{}:
      hn
    case False{}:
      ih

# a table whose frames are at most b gives at most b at each index
def tb.at.le(tb: List<&2, Nat>, +t: U32, +b: Nat, +h: N.T(all.le(tb, b))) -> N.Le(Fr.tb.at(tb, t), b):
  match tb:
    case Nil{}:
      N.le_zero(b)
    case Con{+n, +rest}:
      tb.at.le.if(U32.is_zero(t), n, rest, t, b, Fr.and.l(Nat.is_le(n, b), all.le(rest, b), h),
        tb.at.le(rest, U32.sub(t, 1), b, Fr.and.r(Nat.is_le(n, b), all.le(rest, b), h)))

# Nat facts
# ---------

def ge.true(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> N.Le(b, a):
  match a b:
    case _ 0n:
      N.le_zero(a)
    case 0n 1n+q:
      Empty.absurd(N.Le(1n+q, 0n), N.false_ne_true(h))
    case 1n+p 1n+q:
      ge.true(p, q, h)

def ge.false(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == False{} : Bool}) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), N.true_ne_false(h))
    case 1n+p 1n+q:
      ge.false(p, q, h)

def le.false(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b:
    case 0n 0n:
      Empty.absurd(N.Le(1n, 0n), N.true_ne_false(h))
    case 0n 1n+q:
      Empty.absurd(N.Le(2n+q, 0n), N.true_ne_false(h))
    case 1n+p 0n:
      N.le_zero(p)
    case 1n+p 1n+q:
      le.false(p, q, h)

def max.if(c: Bool, +a: Nat, +b: Nat, h: {Nat.is_ge(a, b) == c : Bool}) ->
  N.Le(a, Bool.pick(Nat, c, a, b)) & N.Le(b, Bool.pick(Nat, c, a, b)):
  match c:
    case True{}:
      (N.le_refl(a), ge.true(a, b, h))
    case False{}:
      (ge.false(a, b, h), N.le_refl(b))

# a <= max a b, and b <= max a b
def max.both(+a: Nat, +b: Nat) -> N.Le(a, Cg.Cg.nat_max(a, b)) & N.Le(b, Cg.Cg.nat_max(a, b)):
  max.if(Nat.is_ge(a, b), a, b, {==})

def max.le.of(+a: Nat, +b: Nat, +e: Nat, +h: N.Le(Cg.Cg.nat_max(a, b), e), q: N.Le(a, Cg.Cg.nat_max(a, b)) & N.Le(b, Cg.Cg.nat_max(a, b))) ->
  N.Le(a, e) & N.Le(b, e):
  (ha, hb) = q
  (N.le_trans(a, Cg.Cg.nat_max(a, b), e, ha, h), N.le_trans(b, Cg.Cg.nat_max(a, b), e, hb, h))

def max.le(+a: Nat, +b: Nat, +e: Nat, h: N.Le(Cg.Cg.nat_max(a, b), e)) -> N.Le(a, e) & N.Le(b, e):
  max.le.of(a, b, e, h, max.both(a, b))

def max.le.l(+a: Nat, +b: Nat, +e: Nat, h: N.Le(Cg.Cg.nat_max(a, b), e)) -> N.Le(a, e):
  Pair.fst(N.Le(a, e), N.Le(b, e), max.le(a, b, e, h))

def max.le.r(+a: Nat, +b: Nat, +e: Nat, h: N.Le(Cg.Cg.nat_max(a, b), e)) -> N.Le(b, e):
  Pair.snd(N.Le(a, e), N.Le(b, e), max.le(a, b, e, h))

def all.le.mono(ns: List<&2, Nat>, +a: Nat, +b: Nat, +hab: N.Le(a, b), +h: N.T(all.le(ns, a))) -> N.T(all.le(ns, b)):
  match ns:
    case Nil{}:
      Unit{}
    case Con{+n, +rest}:
      Fr.and.i(Nat.is_le(n, b), all.le(rest, b), N.le_trans(n, a, b, Fr.and.l(Nat.is_le(n, a), all.le(rest, a), h), hab),
        all.le.mono(rest, a, b, hab, Fr.and.r(Nat.is_le(n, a), all.le(rest, a), h)))

# Calls
# -----

# the table's rest starts with Codegen's frames frs of the earlier compiled
# defs, the newest first, put the oldest first: the def of id 1 + c is at c
def Cons(rest: List<&2, Nat>, frs: List<&2, Nat>, tail: List<&2, Nat>) -> Data:
  {rest == List.reverse.go(&2, Nat, frs, tail) : List<&2, Nat>}

# a list put onto acc in reverse: past the list's length, acc
def rg.get(xs: List<&2, Nat>, +acc: List<&2, Nat>, +i: Nat) ->
  {tb.get(List.reverse.go(&2, Nat, xs, acc), Nat.add(List.length(&2, Nat, xs), i)) == tb.get(acc, i) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +ys}:
      %N.add_succ_r(List.length(&2, Nat, ys), i) : {tb.get(List.reverse.go(&2, Nat, ys, Con{y, acc}), _) == tb.get(acc, i) : Nat}
      rg.get(ys, Con{y, acc}, 1n+i)

def sub.self(a: Nat) -> {Nat.sub(a, a) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      sub.self(p)

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def sub.succ(a: Nat, c: Nat, h: N.Le(1n+c, a)) -> {Nat.sub(a, c) == 1n+Nat.sub(a, 1n+c) : Nat}:
  match a c:
    case 0n _:
      Empty.absurd({Nat.sub(0n, c) == 1n+Nat.sub(0n, 1n+c) : Nat}, h)
    case 1n+p 0n:
      Equal.cong(Nat, Nat, x => 1n+x, p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, sub.zero(p)))
    case 1n+p 1n+q:
      sub.succ(p, q, h)

def cons.get.split(+x: Nat, +xs: List<&2, Nat>, +tail: List<&2, Nat>, +c: Nat,
  r: Either<&2, &2, N.Le(1n+c, List.length(&2, Nat, xs)), {c == List.length(&2, Nat, xs) : Nat}>,
  ih: N.Le(1n+c, List.length(&2, Nat, xs)) ->
    {tb.get(List.reverse.go(&2, Nat, xs, Con{x, tail}), c) == Cg.Cg.frames.at(xs, Nat.sub(List.length(&2, Nat, xs), 1n+c)) : Nat}) ->
  {tb.get(List.reverse.go(&2, Nat, xs, Con{x, tail}), c) == Cg.Cg.frames.at(Con{x, xs}, Nat.sub(List.length(&2, Nat, xs), c)) : Nat}:
  match r:
    case Inl{+h}:
      %Equal.sym(Nat, Nat.sub(List.length(&2, Nat, xs), c), 1n+Nat.sub(List.length(&2, Nat, xs), 1n+c), sub.succ(List.length(&2, Nat, xs), c, h)) :
        {tb.get(List.reverse.go(&2, Nat, xs, Con{x, tail}), c) == Cg.Cg.frames.at(Con{x, xs}, _) : Nat}
      ih(h)
    case Inr{e}:
      %Equal.sym(Nat, c, List.length(&2, Nat, xs), e) :
        {tb.get(List.reverse.go(&2, Nat, xs, Con{x, tail}), _) == Cg.Cg.frames.at(Con{x, xs}, Nat.sub(List.length(&2, Nat, xs), _)) : Nat}
      %Equal.sym(Nat, Nat.sub(List.length(&2, Nat, xs), List.length(&2, Nat, xs)), 0n, sub.self(List.length(&2, Nat, xs))) :
        {tb.get(List.reverse.go(&2, Nat, xs, Con{x, tail}), List.length(&2, Nat, xs)) == Cg.Cg.frames.at(Con{x, xs}, _) : Nat}
      %N.add_zero(List.length(&2, Nat, xs)) : {tb.get(List.reverse.go(&2, Nat, xs, Con{x, tail}), _) == x : Nat}
      rg.get(xs, Con{x, tail}, 0n)

# the frames that the table gives the def of id 1 + c are Codegen's
def cons.get(frs: List<&2, Nat>, +tail: List<&2, Nat>, +c: Nat, h: N.Le(1n+c, List.length(&2, Nat, frs))) ->
  {tb.get(List.reverse.go(&2, Nat, frs, tail), c) == Cg.Cg.frames.at(frs, Nat.sub(List.length(&2, Nat, frs), 1n+c)) : Nat}:
  match frs:
    case Nil{}:
      Empty.absurd({tb.get(tail, c) == 99n : Nat}, h)
    case Con{+x, +xs}:
      cons.get.split(x, xs, tail, c, Z.le.split(c, List.length(&2, Nat, xs), h), hh => cons.get(xs, Con{x, tail}, c, hh))

def cg.call.helper(+rest: List<&2, Nat>, k: Nat, hk: N.Le(k, 7n)) ->
  N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, U32.from_nat(k))), Cg.Cg.frames.helper(U32.to_nat(U32.from_nat(k)))):
  match k:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      Unit{}
    case 3n:
      Unit{}
    case 4n:
      Unit{}
    case 5n:
      Unit{}
    case 6n:
      Unit{}
    case 7n:
      Unit{}
    case 8n+j:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, U32.from_nat(8n+j))), Cg.Cg.frames.helper(U32.to_nat(U32.from_nat(8n+j)))), hk)

def cg.call.def.if(b: Bool, +rest: List<&2, Nat>, +frs: List<&2, Nat>, +tail: List<&2, Nat>, +j: Nat,
  eb: {Nat.is_le(1n+j, List.length(&2, Nat, frs)) == b : Bool}, +hc: Cons(rest, frs, tail), hn: N.Le(List.length(&2, Nat, frs), 8000n), hall: N.T(all.le(rest, 14n))) ->
  N.Le(Fr.tb.at(cg.tb(rest), U32.from_nat(13n+j)), Cg.Cg.frames.def.if(b, frs, Nat.sub(List.length(&2, Nat, frs), 1n+j))):
  match b:
    case True{}:
      +hj : N.Le(1n+j, List.length(&2, Nat, frs)) = N.toLe(1n+j, List.length(&2, Nat, frs), eb)
      +hM : N.Le(13n+j, U32.to_nat(8012)) = N.add_mono(12n, 12n, 1n+j, 8000n, N.le_refl(12n), N.le_trans(1n+j, List.length(&2, Nat, frs), 8000n, hj, hn))
      %Equal.sym(Nat, Fr.tb.at(cg.tb(rest), U32.from_nat(13n+j)), tb.get(cg.tb(rest), 13n+j), tb.at.get(cg.tb(rest), 13n+j, 8012, hM)) :
        N.Le(_, Cg.Cg.frames.at(frs, Nat.sub(List.length(&2, Nat, frs), 1n+j)))
      %Equal.sym(List<&2, Nat>, rest, List.reverse.go(&2, Nat, frs, tail), hc) : N.Le(tb.get(_, j), Cg.Cg.frames.at(frs, Nat.sub(List.length(&2, Nat, frs), 1n+j)))
      %cons.get(frs, tail, j, hj) : N.Le(tb.get(List.reverse.go(&2, Nat, frs, tail), j), _)
      N.le_refl(tb.get(List.reverse.go(&2, Nat, frs, tail), j))
    case False{}:
      tb.at.le(cg.tb(rest), U32.from_nat(13n+j), 99n, Fr.and.i(True{}, all.le(rest, 99n), Unit{}, all.le.mono(rest, 14n, 99n, Unit{}, hall)))

def cg.call.def(+fn: U32, k: Nat, +ek: {U32.to_nat(fn) == k : Nat}, hk: N.Le(8n, k), +rest: List<&2, Nat>, +frs: List<&2, Nat>, +tail: List<&2, Nat>,
  +hc: Cons(rest, frs, tail), hn: N.Le(List.length(&2, Nat, frs), 8000n), hall: N.T(all.le(rest, 14n))) ->
  N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))):
  match k:
    case 8n+(+j):
      +efn : {U32.from_nat(8n+j) == fn : U32} =
        Equal.trans(U32, U32.from_nat(8n+j), U32.from_nat(U32.to_nat(fn)), fn,
          Equal.sym(U32, U32.from_nat(U32.to_nat(fn)), U32.from_nat(8n+j), Equal.cong(Nat, U32, x => U32.from_nat(x), U32.to_nat(fn), 8n+j, ek)),
          Z.from.to(fn))
      %Equal.sym(Nat, U32.to_nat(fn), 8n+j, ek) :
        N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.def.if(Nat.is_le(Nat.sub(_, 7n), List.length(&2, Nat, frs)), frs, Nat.sub(List.length(&2, Nat, frs), Nat.sub(_, 7n))))
      %efn : N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, _)), Cg.Cg.frames.def.if(Nat.is_le(1n+j, List.length(&2, Nat, frs)), frs, Nat.sub(List.length(&2, Nat, frs), 1n+j)))
      %Equal.sym(U32, U32.add(U32.from_nat(5n), U32.from_nat(8n+j)), U32.from_nat(13n+j), Z.add.from(5n, 8n+j)) :
        N.Le(Fr.tb.at(cg.tb(rest), _), Cg.Cg.frames.def.if(Nat.is_le(1n+j, List.length(&2, Nat, frs)), frs, Nat.sub(List.length(&2, Nat, frs), 1n+j)))
      cg.call.def.if(Nat.is_le(1n+j, List.length(&2, Nat, frs)), rest, frs, tail, j, {==}, hc, hn, hall)
    case 0n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 1n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 2n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 3n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 4n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 5n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 6n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)
    case 7n:
      Empty.absurd(N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(False{}, fn, frs, List.length(&2, Nat, frs))), hk)

def cg.call.ge(b: Bool, +fn: U32, eb: {Nat.is_le(U32.to_nat(fn), 7n) == b : Bool}, e: {U32.is_le(fn, 7) == False{} : Bool}) ->
  N.Le(8n, U32.to_nat(fn)):
  match b:
    case True{}:
      Empty.absurd(N.Le(8n, U32.to_nat(fn)),
        N.true_ne_false(Equal.trans(Bool, True{}, U32.is_le(fn, 7), False{},
          Equal.sym(Bool, U32.is_le(fn, 7), True{}, Z.le.to(fn, 7, N.toLe(U32.to_nat(fn), 7n, eb))), e)))
    case False{}:
      le.false(U32.to_nat(fn), 7n, eb)

def cg.call.le.if(b: Bool, +fn: U32, +rest: List<&2, Nat>, +frs: List<&2, Nat>, +tail: List<&2, Nat>, eb: {U32.is_le(fn, 7) == b : Bool},
  +hc: Cons(rest, frs, tail), hn: N.Le(List.length(&2, Nat, frs), 8000n), hall: N.T(all.le(rest, 14n))) ->
  N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call.if(b, fn, frs, List.length(&2, Nat, frs))):
  match b:
    case True{}:
      %Z.from.to(fn) : N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, _)), Cg.Cg.frames.helper(U32.to_nat(_)))
      cg.call.helper(rest, U32.to_nat(fn), Z.le.of(fn, 7, eb))
    case False{}:
      cg.call.def(fn, U32.to_nat(fn), {==}, cg.call.ge(Nat.is_le(U32.to_nat(fn), 7n), fn, {==}, eb), rest, frs, tail, hc, hn, hall)

# the frames of a call, in the table, are at most Codegen's
def cg.call.le(+fn: U32, +rest: List<&2, Nat>, +frs: List<&2, Nat>, +tail: List<&2, Nat>,
  +hc: Cons(rest, frs, tail), hn: N.Le(List.length(&2, Nat, frs), 8000n), hall: N.T(all.le(rest, 14n))) ->
  N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call(fn, frs, List.length(&2, Nat, frs))):
  cg.call.le.if(U32.is_le(fn, 7), fn, rest, frs, tail, {==}, hc, hn, hall)


# a statement whose calls need at most e frames, by Codegen's frames, fits e
# in the table
def cg.cir(+rest: List<&2, Nat>, +frs: List<&2, Nat>, +tail: List<&2, Nat>, +e: Nat, s: Cr.Cir.Stmt,
  +h: N.Le(Cg.Cg.frames.stmt(s, frs, List.length(&2, Nat, frs)), e),
  +hc: Cons(rest, frs, tail), +hn: N.Le(List.length(&2, Nat, frs), 8000n), +hall: N.T(all.le(rest, 14n))) ->
  N.T(FC.cir.fits(cg.tb(rest), e, s)):
  match s:
    case Cr.Cir.Stmt.alloc{r}:
      h
    case Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      h
    case Cr.Cir.Stmt.release{c}:
      h
    case Cr.Cir.Stmt.call{+fn, args, dsts, oz}:
      N.le_trans(Fr.tb.at(cg.tb(rest), U32.add(5, fn)), Cg.Cg.frames.call(fn, frs, List.length(&2, Nat, frs)), e, cg.call.le(fn, rest, frs, tail, hc, hn, hall), h)
    case Cr.Cir.Stmt.seq{+a, +b}:
      Fr.and.i(FC.cir.fits(cg.tb(rest), e, a), FC.cir.fits(cg.tb(rest), e, b),
        cg.cir(rest, frs, tail, e, a, max.le.l(Cg.Cg.frames.stmt(a, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(b, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall),
        cg.cir(rest, frs, tail, e, b, max.le.r(Cg.Cg.frames.stmt(a, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(b, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall))
    case Cr.Cir.Stmt.if{c, +t, +f}:
      Fr.and.i(FC.cir.fits(cg.tb(rest), e, t), FC.cir.fits(cg.tb(rest), e, f),
        cg.cir(rest, frs, tail, e, t, max.le.l(Cg.Cg.frames.stmt(t, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(f, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall),
        cg.cir(rest, frs, tail, e, f, max.le.r(Cg.Cg.frames.stmt(t, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(f, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall))
    case Cr.Cir.Stmt.arm{+inner, +body, rem}:
      Fr.and.i(FC.cir.fits(cg.tb(rest), e, inner), FC.cir.fits(cg.tb(rest), e, body),
        cg.cir(rest, frs, tail, e, inner, max.le.l(Cg.Cg.frames.stmt(inner, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(body, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall),
        cg.cir(rest, frs, tail, e, body, max.le.r(Cg.Cg.frames.stmt(inner, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(body, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall))
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      Fr.and.i(FC.cir.fits(cg.tb(rest), e, inner), FC.cir.fits(cg.tb(rest), e, other),
        cg.cir(rest, frs, tail, e, inner, max.le.l(Cg.Cg.frames.stmt(inner, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(other, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall),
        cg.cir(rest, frs, tail, e, other, max.le.r(Cg.Cg.frames.stmt(inner, frs, List.length(&2, Nat, frs)), Cg.Cg.frames.stmt(other, frs, List.length(&2, Nat, frs)), e, h), hc, hn, hall))
    case Cr.Cir.Stmt.while{c, +body}:
      cg.cir(rest, frs, tail, e, body, h, hc, hn, hall)
    case Cr.Cir.Stmt.nop{}:
      Unit{}
    case Cr.Cir.Stmt.set{r, x}:
      Unit{}
    case Cr.Cir.Stmt.store{k, c, v}:
      Unit{}
    case Cr.Cir.Stmt.emit{v}:
      Unit{}
    case Cr.Cir.Stmt.br_table{x, n}:
      Unit{}
    case Cr.Cir.Stmt.halt{st}:
      Unit{}

# Dispatch
# --------

# each statement of the list fits e
def cases.fit(+tb: List<&2, Nat>, +e: Nat, cs: List<&2, Cr.Cir.Stmt>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      FC.cir.fits(tb, e, c) && cases.fit(tb, e, rest)

def wrap.fits(+tb: List<&2, Nat>, +e: Nat, cs: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat,
  hi: N.T(FC.cir.fits(tb, e, inner)), +hc: N.T(cases.fit(tb, e, cs))) ->
  N.T(FC.cir.fits(tb, e, Mc.M.switch.wrap(cs, inner, rem))):
  match cs:
    case Nil{}:
      hi
    case Con{+c, +rest}:
      wrap.fits(tb, e, rest, Cr.Cir.Stmt.arm{inner, c, rem}, Nat.sub(rem, 1n),
        Fr.and.i(FC.cir.fits(tb, e, inner), FC.cir.fits(tb, e, c), hi, Fr.and.l(FC.cir.fits(tb, e, c), cases.fit(tb, e, rest), hc)),
        Fr.and.r(FC.cir.fits(tb, e, c), cases.fit(tb, e, rest), hc))

# the table's frames at a Nat index are at most b, when its list's are
def tb.get.le(ns: List<&2, Nat>, i: Nat, +b: Nat, h: N.T(all.le(ns, b))) -> N.Le(tb.get(ns, i), b):
  match ns i:
    case Nil{} _:
      N.le_zero(b)
    case Con{+n, +rest} 0n:
      Fr.and.l(Nat.is_le(n, b), all.le(rest, b), h)
    case Con{+n, +rest} 1n+j:
      tb.get.le(rest, j, b, Fr.and.r(Nat.is_le(n, b), all.le(rest, b), h))

# the dispatch's call of the def at j, of id 1 + j
def dispatch.arm(+rest: List<&2, Nat>, +j: Nat, +hj: N.Le(j, 7999n), +hall: N.T(all.le(rest, 14n))) ->
  N.Le(Fr.tb.at(cg.tb(rest), U32.add(5, U32.from_nat(8n+j))), 14n):
  %Equal.sym(U32, U32.add(U32.from_nat(5n), U32.from_nat(8n+j)), U32.from_nat(13n+j), Z.add.from(5n, 8n+j)) :
    N.Le(Fr.tb.at(cg.tb(rest), _), 14n)
  %Equal.sym(Nat, Fr.tb.at(cg.tb(rest), U32.from_nat(13n+j)), tb.get(cg.tb(rest), 13n+j),
      tb.at.get(cg.tb(rest), 13n+j, 8012, N.add_mono(13n, 13n, j, 7999n, N.le_refl(13n), hj))) :
    N.Le(_, 14n)
  tb.get.le(rest, j, 14n, hall)

def dispatch.cases(fs: List<&2, Cg.Cg.Compiled>, +rest: List<&2, Nat>, +j: Nat,
  hj: N.Le(Nat.add(j, List.length(&2, Cg.Cg.Compiled, fs)), 8000n), +hall: N.T(all.le(rest, 14n))) ->
  N.T(cases.fit(cg.tb(rest), 14n, Cg.Cg.dispatch_cases(fs, U32.from_nat(8n+j)))):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Cg.Cg.Compiled{+f, +ar}, +more}:
      +hj2 : N.Le(Nat.add(1n+j, List.length(&2, Cg.Cg.Compiled, more)), 8000n) =
        N.le_rw_l(Nat.add(j, 1n+List.length(&2, Cg.Cg.Compiled, more)), Nat.add(1n+j, List.length(&2, Cg.Cg.Compiled, more)), 8000n,
          N.add_succ_r(j, List.length(&2, Cg.Cg.Compiled, more)), hj)
      Fr.and.i(FC.cir.fits(cg.tb(rest), 14n, Mc.M.fn_call(U32.from_nat(8n+j), Cg.Cg.dispatch_args(ar), [5n, 6n], True{})),
        cases.fit(cg.tb(rest), 14n, Cg.Cg.dispatch_cases(more, U32.from_nat(9n+j))),
        dispatch.arm(rest, j, N.le_trans(1n+j, Nat.add(1n+j, List.length(&2, Cg.Cg.Compiled, more)), 8000n,
          N.le_add_r(1n+j, List.length(&2, Cg.Cg.Compiled, more)), hj2), hall),
        dispatch.cases(more, rest, 1n+j, hj2, hall))

# the dispatch's calls are of compiled defs, which need at most Cg.frames()
def dispatch.fits(fs: List<&2, Cg.Cg.Compiled>, +rest: List<&2, Nat>,
  hl: N.Le(List.length(&2, Cg.Cg.Compiled, fs), 8000n), +hall: N.T(all.le(rest, 14n))) ->
  N.T(FC.cir.fits(cg.tb(rest), 14n, FC.cir.body(Cg.Cg.make_dispatch(fs)))):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +more}:
      Fr.and.i(FC.cir.fits(cg.tb(rest), 14n, Mc.M.switch.wrap(Cg.Cg.dispatch_cases(Con{f, more}, 8),
          Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), List.length(&2, Cr.Cir.Stmt, Cg.Cg.dispatch_cases(Con{f, more}, 8))},
          List.length(&2, Cr.Cir.Stmt, Cg.Cg.dispatch_cases(Con{f, more}, 8)))), True{},
        wrap.fits(cg.tb(rest), 14n, Cg.Cg.dispatch_cases(Con{f, more}, 8),
          Cr.Cir.Stmt.br_table{Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), List.length(&2, Cr.Cir.Stmt, Cg.Cg.dispatch_cases(Con{f, more}, 8))},
          List.length(&2, Cr.Cir.Stmt, Cg.Cg.dispatch_cases(Con{f, more}, 8)), Unit{},
          dispatch.cases(Con{f, more}, rest, 0n, hl, hall)),
        Unit{})

# Compiled defs
# -------------

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# a compiled def of the frames n, after the frames prev of the defs before it,
# the newest first: Codegen found n for its body, n <= Cg.frames(), and the
# defs before it are at most 8000
def Head(f: Cr.Cir.Func, +n: Nat, prev: List<&2, Nat>) -> Data:
  P2({n == Cg.Cg.frames.def(FC.cir.body(f), prev, List.length(&2, Nat, prev)) : Nat},
    P2(N.Le(n, Cg.Cg.frames()), N.Le(List.length(&2, Nat, prev), 8000n)))

# Codegen's compiled defs and their frames, the newest first
def InvN(fs: List<&2, Cg.Cg.Compiled>, frs: List<&2, Nat>) -> Data:
  match fs frs:
    case Nil{} Nil{}:
      Unit
    case Con{Cg.Cg.Compiled{f, _}, rest} Con{+n, +ns}:
      P2(Head(f, n, ns), InvN(rest, ns))
    case _ _:
      Empty

# the compiled defs and their frames, the oldest first, after the frames prev
def InvO(fs: List<&2, Cg.Cg.Compiled>, ns: List<&2, Nat>, +prev: List<&2, Nat>) -> Data:
  match fs ns:
    case Nil{} Nil{}:
      Unit
    case Con{Cg.Cg.Compiled{f, _}, rest} Con{+n, +more}:
      P2(Head(f, n, prev), InvO(rest, more, Con{n, prev}))
    case _ _:
      Empty

# the invariant, the oldest first
def inv.rev(fs: List<&2, Cg.Cg.Compiled>, frs: List<&2, Nat>, +da: List<&2, Cg.Cg.Compiled>, +na: List<&2, Nat>,
  h: InvN(fs, frs), ha: InvO(da, na, frs)) ->
  InvO(List.reverse.go(&2, Cg.Cg.Compiled, fs, da), List.reverse.go(&2, Nat, frs, na), Nil{}):
  match fs frs:
    case Nil{} Nil{}:
      ha
    case Con{Cg.Cg.Compiled{+f, +ar}, +rest} Con{+n, +ns}:
      (hh, ht) = h
      inv.rev(rest, ns, Con{Cg.Cg.Compiled{f, ar}, da}, Con{n, na}, ht, (hh, ha))
    case Nil{} Con{n, ns}:
      Empty.absurd(InvO(da, List.reverse.go(&2, Nat, Con{n, ns}, na), Nil{}), h)
    case Con{c, rest} Nil{}:
      Empty.absurd(InvO(List.reverse.go(&2, Cg.Cg.Compiled, Con{c, rest}, da), na, Nil{}), h)

def inv.all(fs: List<&2, Cg.Cg.Compiled>, ns: List<&2, Nat>, +prev: List<&2, Nat>, h: InvO(fs, ns, prev)) -> N.T(all.le(ns, 14n)):
  match fs ns:
    case Nil{} Nil{}:
      Unit{}
    case Con{Cg.Cg.Compiled{+f, +ar}, +rest} Con{+n, +more}:
      (hh, ht) = h
      (_, (hle, _)) = hh
      Fr.and.i(Nat.is_le(n, 14n), all.le(more, 14n), hle, inv.all(rest, more, Con{n, prev}, ht))
    case Nil{} Con{n, more}:
      Empty.absurd(N.T(all.le(Con{n, more}, 14n)), h)
    case Con{c, rest} Nil{}:
      Unit{}

def inv.len(fs: List<&2, Cg.Cg.Compiled>, ns: List<&2, Nat>, +prev: List<&2, Nat>, h: InvO(fs, ns, prev)) ->
  {List.length(&2, Cg.Cg.Compiled, fs) == List.length(&2, Nat, ns) : Nat}:
  match fs ns:
    case Nil{} Nil{}:
      {==}
    case Con{Cg.Cg.Compiled{+f, +ar}, +rest} Con{+n, +more}:
      (_, ht) = h
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Cg.Cg.Compiled, rest), List.length(&2, Nat, more), inv.len(rest, more, Con{n, prev}, ht))
    case Nil{} Con{n, more}:
      Empty.absurd({0n == 1n+List.length(&2, Nat, more) : Nat}, h)
    case Con{c, rest} Nil{}:
      Empty.absurd({1n+List.length(&2, Cg.Cg.Compiled, rest) == 0n : Nat}, h)

# a function that needs 1 + m frames, when its body's calls need at most m
def valid.at.of(+tb: List<&2, Nat>, f: Wa.Wasm.Func, +m: Nat, h: N.T(Fr.fits(tb, m, Fr.body.of(Some{f})))) ->
  N.T(Fr.valid.at(tb, Some{f}, 1n+m)):
  match f:
    case Wa.Wasm.Func{t, l, body}:
      h

def vl.head(+rest: List<&2, Nat>, +f: Cr.Cir.Func, +n: Nat, +prev: List<&2, Nat>, +more: List<&2, Nat>, +ti: U32, +bti: U32,
  hh: Head(f, n, prev), +hc: Cons(rest, prev, Con{n, more}), +hall: N.T(all.le(rest, 14n))) ->
  N.T(Fr.valid.at(cg.tb(rest), Some{Cr.Cir.func.compile(f, ti, bti)}, n)):
  (en, (_, hl)) = hh
  +s = Cg.Cg.frames.stmt(FC.cir.body(f), prev, List.length(&2, Nat, prev))
  %Equal.sym(Nat, n, 1n+s, en) : N.T(Fr.valid.at(cg.tb(rest), Some{Cr.Cir.func.compile(f, ti, bti)}, _))
  valid.at.of(cg.tb(rest), Cr.Cir.func.compile(f, ti, bti), s,
    FC.tr.func(cg.tb(rest), s, f, ti, bti, cg.cir(rest, prev, Con{n, more}, s, FC.cir.body(f), N.le_refl(s), hc, hl, hall)))

# the compiled defs, the oldest first, need the frames ns of the table, whose
# rest is the frames prev of the defs before them, then ns
def vl(+rest: List<&2, Nat>, fs: List<&2, Cg.Cg.Compiled>, ns: List<&2, Nat>, +prev: List<&2, Nat>, +ti: U32, +bti: U32,
  h: InvO(fs, ns, prev), +hc: Cons(rest, prev, ns), +hall: N.T(all.le(rest, 14n))) ->
  N.T(Fr.valid.list(cg.tb(rest), Cr.Cir.func.all(Cg.Cg.extract_funcs(fs), ti, bti), ns)):
  match fs ns:
    case Nil{} Nil{}:
      Unit{}
    case Con{Cg.Cg.Compiled{+f, +ar}, +more} Con{+n, +ms}:
      (hh, ht) = h
      Fr.and.i(Fr.valid.at(cg.tb(rest), Some{Cr.Cir.func.compile(f, ti, bti)}, n),
        Fr.valid.list(cg.tb(rest), Cr.Cir.func.all(Cg.Cg.extract_funcs(more), U32.inc(ti), U32.inc(bti)), ms),
        vl.head(rest, f, n, prev, ms, ti, bti, hh, hc, hall),
        vl(rest, more, ms, Con{n, prev}, U32.inc(ti), U32.inc(bti), ht, hc, hall))
    case Nil{} Con{n, ms}:
      Unit{}
    case Con{c, more} Nil{}:
      Empty.absurd(N.T(Fr.valid.list(cg.tb(rest), Cr.Cir.func.all(Cg.Cg.extract_funcs(Con{c, more}), ti, bti), Nil{})), h)

# The loop
# --------

# Codegen's loop state: its compiled defs and frames, and the next id, 1 +
# their count, at most 8000
def Acc(acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{cid, _, _, _, _, fs, frs}:
      P2(InvN(fs, frs), P2({U32.to_nat(cid) == 1n+List.length(&2, Nat, frs) : Nat}, N.Le(U32.to_nat(cid), 8000n)))

def T.of(b: Bool, e: {b == True{} : Bool}) -> N.T(b):
  N.toT(b, e)

def T.to(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def acc.commit(ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>, +k: List<&2, Word(8n)>, +info: U32, +smeta: U32,
  +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +ar: Nat, +nf: Nat,
  hok: {ok == U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n) && Nat.is_le(nf, Cg.Cg.frames()) : Bool},
  hnf: {nf == Cg.Cg.frames.def(body, frs, Nat.sub(U32.to_nat(cid), 1n)) : Nat},
  +hcid: {U32.is_lt(cid, 8000) == True{} : Bool},
  hacc: Acc(Cg.Cg.LoopAcc{cid, bud0, seen, cg, meta, funcs, frs})) ->
  Acc(Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, frs, k, info, smeta, Cr.Cir.Func{p, regs, body, ret, oom}, ar, nf)):
  match ok:
    case False{}:
      hacc
    case True{}:
      (hi, (+ec, hb)) = hacc
      +L = List.length(&2, Nat, frs)
      +einc : {U32.to_nat(U32.inc(cid)) == 1n+U32.to_nat(cid) : Nat} = CSz.u32.inc_of_lt(cid, 8000, hcid)
      +hlt : N.Le(1n+U32.to_nat(cid), 8000n) = Z.lt.of(cid, 8000, hcid)
      +e1 : {nf == Cg.Cg.frames.def(body, frs, L) : Nat} =
        %sub.zero(L) : {nf == Cg.Cg.frames.def(body, frs, _) : Nat}
        %ec : {nf == Cg.Cg.frames.def(body, frs, Nat.sub(_, 1n)) : Nat}
        hnf
      +hle : N.Le(nf, Cg.Cg.frames()) =
        Fr.and.r(U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n), Nat.is_le(nf, Cg.Cg.frames()),
          T.of(U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n) && Nat.is_le(nf, Cg.Cg.frames()),
            Equal.sym(Bool, True{}, U32.is_ne(bud1, 0) && Nat.is_le(regs, 64n) && Nat.is_le(nf, Cg.Cg.frames()), hok)))
      +hlen : N.Le(L, 8000n) =
        N.weaken(L, 8000n, N.weaken(1n+L, 8000n, (%ec : N.Le(1n+_, 8000n); hlt)))
      (((e1, (hle, hlen)), hi),
        (Equal.trans(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid), 2n+L, einc, Equal.cong(Nat, Nat, x => 1n+x, U32.to_nat(cid), 1n+L, ec)),
          (%Equal.sym(Nat, U32.to_nat(U32.inc(cid)), 1n+U32.to_nat(cid), einc) : N.Le(_, 8000n); hlt)))

def acc.built(res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +hcid: {U32.is_lt(cid, 8000) == True{} : Bool}, hacc: Acc(Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})) ->
  Acc(Cg.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs)):
  match res:
    case None{}:
      hacc
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      +nf = Cg.Cg.frames.def(wrapped, frs, Nat.sub(U32.to_nat(cid), 1n))
      acc.commit(U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n) && Nat.is_le(nf, Cg.Cg.frames()),
        cid, bud, bud1, seen, cg, meta, funcs, frs, k, info, smeta, ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), wrapped,
        [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], ar, nf, {==}, {==}, hcid, hacc)

def acc.sig(sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  +hcid: {U32.is_lt(cid, 8000) == True{} : Bool}, hacc: Acc(Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})) ->
  Acc(Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match sr:
    case Cg.Cg.SigRes.bad{}:
      hacc
    case Cg.Cg.SigRes.any{}:
      hacc
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      acc.built(Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs, frs, hcid, hacc)

def acc.if(ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  hcid: {ok == True{} : Bool} -> {U32.is_lt(cid, 8000) == True{} : Bool}, hacc: Acc(Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, funcs, frs})) ->
  Acc(Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs)):
  match ok:
    case False{}:
      hacc
    case True{}:
      acc.sig(Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, frs, hcid({==}), hacc)

def acc.def(+k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, acc: Cg.Cg.LoopAcc, hacc: Acc(acc)) ->
  Acc(Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs, +frs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      acc.if(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.Cg.takes_term(v),
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, frs,
        h => T.to(U32.is_lt(cid, 8000),
          Fr.and.r(U32.is_le(sz, 640), U32.is_lt(cid, 8000),
            Fr.and.r(Bool.not(is_dup) && Bool.not(is_prim), ok_size,
              Fr.and.l((Bool.not(is_dup) && Bool.not(is_prim)) && ok_size, Cg.Cg.takes_term(v),
                T.of(Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.Cg.takes_term(v), h))))),
        hacc)

def acc.defs(ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie, +acc: Cg.Cg.LoopAcc, hacc: Acc(acc)) ->
  Acc(Cg.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc)):
  match ds es:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      acc.defs(rds, res, ids, refs, rc, consts,
        Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc),
        acc.def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hacc))
    case Nil{} _:
      hacc
    case Con{_, _} Nil{}:
      hacc

# The module
# ----------

def T.fl(fl: List<&2, Nat>) -> List<&2, Nat>:
  cg.tb(fl)

# run, of the machine's code, needs Compiler.depth() frames
def mod.run(+fl: List<&2, Nat>, +k: U32) ->
  N.T(Fr.valid.at(cg.tb(fl), Some{Cr.Cir.run(Mc.Mach.code(), Mc.Mach.regs(), k)}, C.Compiler.depth())):
  Fr.and.true(Fr.fits(cg.tb(fl), 15n, Cr.Cir.code.stmt(8, [], Mc.Mach.code(), 0n, [])),
    FC.tr.stmt(cg.tb(fl), 15n, 8, [], Mc.Mach.code(), 0n, [], Unit{}, Unit{}))

# cg_dispatch and the compiled defs, of Codegen's defs fs, the oldest first
def mod.cg(+fl: List<&2, Nat>, +fs: List<&2, Cg.Cg.Compiled>, +ti: U32, +bti: U32,
  hi: InvO(fs, fl, Nil{}), hl: N.Le(List.length(&2, Cg.Cg.Compiled, fs), 8000n), +hall: N.T(all.le(fl, 14n))) ->
  N.T(Fr.valid.list(cg.tb(fl), Cr.Cir.func.all(Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}, ti, bti), cg.tb.d(fl))):
  Fr.and.i(Fr.valid.at(cg.tb(fl), Some{Cr.Cir.func.compile(Cg.Cg.make_dispatch(fs), ti, bti)}, 1n+Cg.Cg.frames()),
    Fr.valid.list(cg.tb(fl), Cr.Cir.func.all(Cg.Cg.extract_funcs(fs), U32.inc(ti), U32.inc(bti)), fl),
    valid.at.of(cg.tb(fl), Cr.Cir.func.compile(Cg.Cg.make_dispatch(fs), ti, bti), Cg.Cg.frames(),
      FC.tr.func(cg.tb(fl), 14n, Cg.Cg.make_dispatch(fs), ti, bti, dispatch.fits(fs, fl, hl, hall))),
    vl(fl, fs, fl, Nil{}, U32.inc(ti), U32.inc(bti), hi, {==}, hall))

# the machine's helpers, then cg_dispatch and the compiled defs
def mod.core(+fl: List<&2, Nat>, +d: Cr.Cir.Func, +e: List<&2, Cr.Cir.Func>, +ti: U32, +bti: U32,
  h: N.T(Fr.valid.list(cg.tb(fl),
    Cr.Cir.func.all(Con{d, e}, U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(ti))))))),
      U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(bti)))))))), cg.tb.d(fl)))) ->
  N.T(Fr.valid.list(cg.tb(fl), Cr.Cir.func.all(List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{d, e}), ti, bti), cg.tb.h(fl))):
  h

# the module's functions need the table's frames
def mod.funcs(+fl: List<&2, Nat>, +k: U32, +funcs: List<&2, Cr.Cir.Func>, +nf: U32,
  hf: N.T(Fr.valid.list(cg.tb(fl), Cr.Cir.func.all(funcs, 5, U32.add(5, nf)), cg.tb.h(fl)))) ->
  N.T(Fr.valid.list(cg.tb(fl), Con{Cr.Cir.alloc(k), Con{Cr.Cir.run(Mc.Mach.code(), Mc.Mach.regs(), k), Con{Cr.Cir.fn.alloc(),
    Con{Cr.Cir.fn.make(), Con{Cr.Cir.fn.release(), Cr.Cir.func.all(funcs, 5, U32.add(5, nf))}}}}}, cg.tb(fl))):
  +TB = cg.tb(fl)
  +R5 = Cr.Cir.func.all(funcs, 5, U32.add(5, nf))
  +R4 : List<&2, Wa.Wasm.Func> = Con{Cr.Cir.fn.release(), R5}
  +R3 : List<&2, Wa.Wasm.Func> = Con{Cr.Cir.fn.make(), R4}
  +R2 : List<&2, Wa.Wasm.Func> = Con{Cr.Cir.fn.alloc(), R3}
  +R1 : List<&2, Wa.Wasm.Func> = Con{Cr.Cir.run(Mc.Mach.code(), Mc.Mach.regs(), k), R2}
  +N4 : List<&2, Nat> = Con{1n, cg.tb.h(fl)}
  +N3 : List<&2, Nat> = Con{2n, N4}
  +N2 : List<&2, Nat> = Con{1n, N3}
  +N1 : List<&2, Nat> = Con{C.Compiler.depth(), N2}
  Fr.and.i(Fr.valid.at(TB, Some{Cr.Cir.alloc(k)}, 1n), Fr.valid.list(TB, R1, N1), Unit{},
    Fr.and.i(Fr.valid.at(TB, Some{Cr.Cir.run(Mc.Mach.code(), Mc.Mach.regs(), k)}, C.Compiler.depth()), Fr.valid.list(TB, R2, N2), mod.run(fl, k),
      Fr.and.i(Fr.valid.at(TB, Some{Cr.Cir.fn.alloc()}, 1n), Fr.valid.list(TB, R3, N3), Unit{},
        Fr.and.i(Fr.valid.at(TB, Some{Cr.Cir.fn.make()}, 2n), Fr.valid.list(TB, R4, N4), Unit{},
          Fr.and.i(Fr.valid.at(TB, Some{Cr.Cir.fn.release()}, 1n), Fr.valid.list(TB, R5, cg.tb.h(fl)), Unit{}, hf)))))

def len.rg(xs: List<&2, Cg.Cg.Compiled>, +acc: List<&2, Cg.Cg.Compiled>) ->
  {List.length(&2, Cg.Cg.Compiled, List.reverse.go(&2, Cg.Cg.Compiled, xs, acc)) ==
    Nat.add(List.length(&2, Cg.Cg.Compiled, xs), List.length(&2, Cg.Cg.Compiled, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, List.length(&2, Cg.Cg.Compiled, List.reverse.go(&2, Cg.Cg.Compiled, rest, Con{x, acc})),
        Nat.add(List.length(&2, Cg.Cg.Compiled, rest), 1n+List.length(&2, Cg.Cg.Compiled, acc)),
        1n+Nat.add(List.length(&2, Cg.Cg.Compiled, rest), List.length(&2, Cg.Cg.Compiled, acc)),
        len.rg(rest, Con{x, acc}), N.add_succ_r(List.length(&2, Cg.Cg.Compiled, rest), List.length(&2, Cg.Cg.Compiled, acc)))

def invN.len(fs: List<&2, Cg.Cg.Compiled>, frs: List<&2, Nat>, h: InvN(fs, frs)) ->
  {List.length(&2, Cg.Cg.Compiled, fs) == List.length(&2, Nat, frs) : Nat}:
  match fs frs:
    case Nil{} Nil{}:
      {==}
    case Con{Cg.Cg.Compiled{+f, +ar}, +rest} Con{+n, +ns}:
      (_, ht) = h
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Cg.Cg.Compiled, rest), List.length(&2, Nat, ns), invN.len(rest, ns, ht))
    case Nil{} Con{n, ns}:
      Empty.absurd({0n == 1n+List.length(&2, Nat, ns) : Nat}, h)
    case Con{c, rest} Nil{}:
      Empty.absurd({1n+List.length(&2, Cg.Cg.Compiled, rest) == 0n : Nat}, h)

# the frames of Codegen's compiled defs, the oldest first
def cg.fl(acc: Cg.Cg.LoopAcc) -> List<&2, Nat>:
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, _, _, _, frs}:
      List.reverse.go(&2, Nat, frs, Nil{})

def mod.hosts.of(+fl: List<&2, Nat>, +fs: List<&2, Cg.Cg.Compiled>, +cells: List<&2, Cr.Cir.Cell>,
  hi: InvO(fs, fl, Nil{}), hl: N.Le(List.length(&2, Cg.Cg.Compiled, fs), 8000n), +hall: N.T(all.le(fl, 14n))) ->
  N.T(Fr.hosts(cg.tb(fl), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
    List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)}), cells), C.Compiler.depth())):
  +funcs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)})
  +X = Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), funcs, cells)
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +nf = Cr.Wasm.encode.len(Cr.Cir.Func, funcs)
  Fr.and.i(Fr.hosts.funcs(cg.tb(fl), X),
    Fr.hosts.at(cg.tb(fl), X, C.Compiler.depth(), Wa.Wasm.name.alloc()) && Fr.hosts.at(cg.tb(fl), X, C.Compiler.depth(), Wa.Wasm.name.run()),
    mod.funcs(fl, k, funcs, nf,
      mod.core(fl, Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs), 5, U32.add(5, nf),
        mod.cg(fl, fs, U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(5))))))),
          U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.inc(U32.add(5, nf)))))))), hi, hl, hall))),
    Fr.and.i(Fr.hosts.at(cg.tb(fl), X, C.Compiler.depth(), Wa.Wasm.name.alloc()), Fr.hosts.at(cg.tb(fl), X, C.Compiler.depth(), Wa.Wasm.name.run()),
      Unit{}, mod.run(fl, k)))

# the module of Codegen's final loop state fits the table of its frames. The
# kernel converts two types that differ by unfolding them, and these unfold
# to the frames check of the whole module, so each step rewrites by an
# equation of their parts instead (here and in cg.hosts)
def mod.hosts(+ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie,
  +rev_fs: List<&2, Cg.Cg.Compiled>, +frs: List<&2, Nat>,
  hacc: Acc(Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, rev_fs, frs}), +cells: List<&2, Cr.Cir.Cell>) ->
  N.T(Fr.hosts(cg.tb(cg.fl(Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, rev_fs, frs})), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
    CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, rev_fs, frs})), cells),
    C.Compiler.depth())):
  (+hn, (ec, hb)) = hacc
  +fs = List.reverse(&2, Cg.Cg.Compiled, rev_fs)
  +fl = List.reverse.go(&2, Nat, frs, Nil{})
  +funcs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), Con{Cg.Cg.make_dispatch(fs), Cg.Cg.extract_funcs(fs)})
  +hi : InvO(fs, fl, Nil{}) = inv.rev(rev_fs, frs, Nil{}, Nil{}, hn, Unit{})
  +el : {List.length(&2, Cg.Cg.Compiled, fs) == List.length(&2, Nat, frs) : Nat} =
    Equal.trans(Nat, List.length(&2, Cg.Cg.Compiled, fs), Nat.add(List.length(&2, Cg.Cg.Compiled, rev_fs), 0n), List.length(&2, Nat, frs),
      len.rg(rev_fs, Nil{}),
      Equal.trans(Nat, Nat.add(List.length(&2, Cg.Cg.Compiled, rev_fs), 0n), List.length(&2, Cg.Cg.Compiled, rev_fs), List.length(&2, Nat, frs),
        N.add_zero(List.length(&2, Cg.Cg.Compiled, rev_fs)), invN.len(rev_fs, frs, hn)))
  +hl : N.Le(List.length(&2, Cg.Cg.Compiled, fs), 8000n) =
    %Equal.sym(Nat, List.length(&2, Cg.Cg.Compiled, fs), List.length(&2, Nat, frs), el) : N.Le(_, 8000n)
    N.weaken(List.length(&2, Nat, frs), 8000n, (%ec : N.Le(_, 8000n); hb))
  +ef : {funcs == CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, rev_fs, frs})) :
    List<&2, Cr.Cir.Func>} = {==}
  +eg : {fl == cg.fl(Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, rev_fs, frs}) : List<&2, Nat>} = {==}
  %eg : N.T(Fr.hosts(cg.tb(_), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
    CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, Cg.Cg.LoopAcc{cid, bud, seen, cg, meta, rev_fs, frs})), cells),
    C.Compiler.depth()))
  %ef : N.T(Fr.hosts(cg.tb(fl), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), _, cells), C.Compiler.depth()))
  mod.hosts.of(fl, fs, cells, hi, hl, inv.all(fs, fl, Nil{}, hi))

def mod.hosts.acc(+ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, acc: Cg.Cg.LoopAcc,
  hacc: Acc(acc), +cells: List<&2, Cr.Cir.Cell>) ->
  N.T(Fr.hosts(cg.tb(cg.fl(acc)), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
    CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, acc)), cells), C.Compiler.depth())):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +rev_fs, +frs}:
      mod.hosts(ds, es, ids, refs, cid, bud, seen, cg, meta, rev_fs, frs, hacc, cells)

# Codegen's loop of the book ds, as Cg.compile runs it
def acc.final(+ds: List<&2, Bk.Def>) -> Cg.Cg.LoopAcc:
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +rc = Cg.Cg.ref_scan.defs(ds, es, Mc.Img.Trie.none{})
  +prims = Mc.Img.prims(ds, refs)
  +consts = Cg.Cg.consts.go(ds, es, Mc.Img.Trie.none{})
  Cg.Cg.compile_defs(ds, es, ids, refs, rc, consts, Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}})

def acc.final.ok(+ds: List<&2, Bk.Def>) -> Acc(acc.final(ds)):
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +rc = Cg.Cg.ref_scan.defs(ds, es, Mc.Img.Trie.none{})
  +prims = Mc.Img.prims(ds, refs)
  +consts = Cg.Cg.consts.go(ds, es, Mc.Img.Trie.none{})
  acc.defs(ds, es, ids, refs, rc, consts, Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}, Nil{}},
    (Unit{}, ({==}, Unit{})))

# the compiled module of the book ds fits the table of its frames
def cg.hosts(+ds: List<&2, Bk.Def>) ->
  N.T(Fr.hosts(cg.tb(cg.fl(acc.final(ds))), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(),
    CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds))), C.Compiler.depth())):
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +cells = CgS.Result.cells(Cg.Cg.compile(ds))
  +ec : {Cg.Cg.compile.done(ds, es, ids, refs, acc.final(ds)) == Cg.Cg.compile(ds) : Cg.Cg.Result} = {==}
  %ec : N.T(Fr.hosts(cg.tb(cg.fl(acc.final(ds))), Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(_), cells),
    C.Compiler.depth()))
  mod.hosts.acc(ds, es, ids, refs, acc.final(ds), acc.final.ok(ds), cells)
