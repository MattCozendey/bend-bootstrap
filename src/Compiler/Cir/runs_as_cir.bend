# Compiler/Cir: layer A of the proofs of the laws (Compiler/proof.bend)
# =====================================================================
#
# Multi-frame uniform-fuel lockstep (u.*) for Cir.module.with(prog, regs, funcs, cells):
# for any well-formed program prog and helper functions funcs (V.ok.stmt.with,
# V.ok.funcs, CS.OomsOk, local/code-size bounds), if Wasm.run with fuel f0 on
# Engine{m, []} gives x (result or out_of_memory), then with ONE uniform fuel
# 41 + u.Fuel(f0, 1) (independent of gs), Wasm.run on Engine{m, gs} gives x or
# out_of_memory after a refused grow.

import Base
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../impl.bend as C
import ../need_big.bend as N
import ../img_small.bend as G
import ./halt.bend as PH
import ./more_fuel.bend as MF
import ./module_round_trip.bend as M
import ./module_valid.bend as V
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_code_size.bend as CS
import ./simulation_alloc_run.bend as AF
import ./simulation_start_memory.bend as IN

# Basic utilities for u.*
# -----------------------

def u.EXM(-B: Wa.Wasm.Memory -> Data) -> Data:
  Sigma<&2, &2, Wa.Wasm.Memory, m => B(m)>

def u.EXU(-B: U32 -> Data) -> Data:
  Sigma<&2, &2, U32, n => B(n)>

def u.and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def u.and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: Empty.absurd({b == True{} : Bool}, N.false_ne_true(h))

def u.or.not_l(a: Bool, -b: Bool, ha: {a == False{} : Bool}, h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: h
    case True{}: Empty.absurd({b == True{} : Bool}, N.true_ne_false(ha))

def u.nat.eq(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: Empty.absurd({0n == 1n+q : Nat}, N.false_ne_true(h))
    case 1n+p 0n: Empty.absurd({1n+p == 0n : Nat}, N.false_ne_true(h))
    case 1n+p 1n+q: Equal.cong(Nat, Nat, z => 1n+z, p, q, u.nat.eq(p, q, h))

def u.lt.le(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n: Empty.absurd(N.Le(1n, 0n), N.false_ne_true(h))
    case 0n 1n+q: N.le_zero(q)
    case 1n+p 0n: Empty.absurd(N.Le(2n+p, 0n), N.false_ne_true(h))
    case 1n+p 1n+q: u.lt.le(p, q, h)

def u.sub0(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def u.le.sub1(+h: Nat, +k: Nat, le: N.Le(h, 1n+k)) -> N.Le(Nat.sub(h, 1n), k):
  match h:
    case 0n: N.le_zero(k)
    case 1n+(+p): N.le_rw_l(p, Nat.sub(p, 0n), k, Equal.sym(Nat, Nat.sub(p, 0n), p, u.sub0(p)), le)

def u.le.sub2(+h: Nat, +k: Nat, le: N.Le(h, 2n+k)) -> N.Le(Nat.sub(h, 2n), k):
  match h:
    case 0n: N.le_zero(k)
    case 1n: N.le_zero(k)
    case 2n+(+p): N.le_rw_l(p, Nat.sub(p, 0n), k, Equal.sym(Nat, Nat.sub(p, 0n), p, u.sub0(p)), le)

def u.le.add(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+q: {==}
    case 1n+p 0n: Empty.absurd({1n+Nat.add(p, Nat.sub(0n, 1n+p)) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q): Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, u.le.add(p, q, h))

def u.sub.ge(c: Nat, +N0: Nat, j: Nat, h: N.Le(j, c)) -> N.Le(N0, Nat.sub(Nat.add(c, N0), j)):
  match c j:
    case 0n 0n:
      N.le_rw_r(N0, N0, Nat.sub(N0, 0n), Equal.sym(Nat, Nat.sub(N0, 0n), N0, u.sub0(N0)), N.le_refl(N0))
    case 1n+d 0n: N.le_add_l(1n+d, N0)
    case 0n 1n+q: Empty.absurd(N.Le(N0, Nat.sub(N0, 1n+q)), h)
    case 1n+d 1n+q: u.sub.ge(d, N0, q, h)

def u.sub.le(a: Nat, b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n 0n: Unit{}
    case 0n 1n+_: Unit{}
    case 1n+p 0n: N.le_refl(1n+p)
    case 1n+(+p) 1n+(+q): N.le_trans(Nat.sub(p, q), p, 1n+p, u.sub.le(p, q), N.le_succ(p, p, N.le_refl(p)))

def u.len.set(xs: List<&2, U32>, i: Nat, +v: U32) ->
  {List.length(&2, U32, List.set(&2, U32, xs, i, v)) == List.length(&2, U32, xs) : Nat}:
  match xs i:
    case Nil{} _: {==}
    case Con{_, _} 0n: {==}
    case Con{_, +t} 1n+(+q): Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.set(&2, U32, t, q, v)), List.length(&2, U32, t), u.len.set(t, q, v))

def u.get.set(xs: List<&2, U32>, i: Nat, +v: U32, h: N.Le(1n+i, List.length(&2, U32, xs))) ->
  {List.get(&2, U32, List.set(&2, U32, xs, i, v), i) == Some{v} : Maybe<&2, U32>}:
  match xs i:
    case Nil{} _: Empty.absurd({List.get(&2, U32, Nil{}, i) == Some{v} : Maybe<&2, U32>}, h)
    case Con{_, _} 0n: {==}
    case Con{_, t} 1n+q: u.get.set(t, q, v, h)

def u.len.take(-A: Data, xs: List<&2, A>, n: Nat, h: N.Le(n, List.length(&2, A, xs))) ->
  {List.length(&2, A, List.take(&2, A, xs, n)) == n : Nat}:
  match xs n:
    case Nil{} 0n: {==}
    case Con{_, _} 0n: {==}
    case Nil{} 1n+p: Empty.absurd({0n == 1n+p : Nat}, h)
    case Con{_, +t} 1n+(+p): Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.take(&2, A, t, p)), p, u.len.take(A, t, p, h))

def u.len.rev.go(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.length(&2, A, List.reverse.go(&2, A, xs, acc)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, acc)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, List.length(&2, A, List.reverse.go(&2, A, rest, Con{x, acc})),
        Nat.add(List.length(&2, A, rest), 1n+List.length(&2, A, acc)),
        1n+Nat.add(List.length(&2, A, rest), List.length(&2, A, acc)),
        u.len.rev.go(A, rest, Con{x, acc}),
        N.add_succ_r(List.length(&2, A, rest), List.length(&2, A, acc)))

def u.len.rev(-A: Data, +xs: List<&2, A>) -> {List.length(&2, A, List.reverse(&2, A, xs)) == List.length(&2, A, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, A, List.reverse(&2, A, xs)), Nat.add(List.length(&2, A, xs), 0n), List.length(&2, A, xs),
    u.len.rev.go(A, xs, Nil{}), N.add_zero(List.length(&2, A, xs)))

def u.len.rep(-A: Data, n: Nat, +v: A) -> {List.length(&2, A, List.replicate(A, n, v)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.replicate(A, p, v)), p, u.len.rep(A, p, v))

def u.app.assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{x, +t}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, t, ys), zs), List.append(&2, A, t, List.append(&2, A, ys, zs)),
        u.app.assoc(A, t, ys, zs))

def u.app.nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{x, +t}: Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, t, Nil{}), t, u.app.nil(A, t))

def u.rev.go.app(-A: Data, xs: List<&2, A>, +acc: List<&2, A>) ->
  {List.reverse.go(&2, A, xs, acc) == List.append(&2, A, List.reverse(&2, A, xs), acc) : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, A>, List.reverse.go(&2, A, t, Con{x, acc}),
        List.append(&2, A, List.reverse(&2, A, t), Con{x, acc}),
        List.append(&2, A, List.reverse.go(&2, A, t, [x]), acc),
        u.rev.go.app(A, t, Con{x, acc}),
        Equal.trans(List<&2, A>, List.append(&2, A, List.reverse(&2, A, t), Con{x, acc}),
          List.append(&2, A, List.append(&2, A, List.reverse(&2, A, t), [x]), acc),
          List.append(&2, A, List.reverse.go(&2, A, t, [x]), acc),
          Equal.sym(List<&2, A>, List.append(&2, A, List.append(&2, A, List.reverse(&2, A, t), [x]), acc),
            List.append(&2, A, List.reverse(&2, A, t), Con{x, acc}), u.app.assoc(A, List.reverse(&2, A, t), [x], acc)),
          Equal.cong(List<&2, A>, List<&2, A>, z => List.append(&2, A, z, acc),
            List.append(&2, A, List.reverse(&2, A, t), [x]), List.reverse.go(&2, A, t, [x]),
            Equal.sym(List<&2, A>, List.reverse.go(&2, A, t, [x]), List.append(&2, A, List.reverse(&2, A, t), [x]), u.rev.go.app(A, t, [x])))))

def u.rev.cons(-A: Data, +x: A, +xs: List<&2, A>) ->
  {List.reverse(&2, A, Con{x, xs}) == List.append(&2, A, List.reverse(&2, A, xs), [x]) : List<&2, A>}:
  u.rev.go.app(A, xs, [x])

def u.rev.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.reverse(&2, A, List.append(&2, A, xs, ys)) == List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, xs)) : List<&2, A>}:
  match xs:
    case Nil{}: Equal.sym(List<&2, A>, List.append(&2, A, List.reverse(&2, A, ys), Nil{}), List.reverse(&2, A, ys), u.app.nil(A, List.reverse(&2, A, ys)))
    case Con{+x, +t}:
      Equal.trans(List<&2, A>, List.reverse(&2, A, Con{x, List.append(&2, A, t, ys)}),
        List.append(&2, A, List.reverse(&2, A, List.append(&2, A, t, ys)), [x]),
        List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, t})),
        u.rev.cons(A, x, List.append(&2, A, t, ys)),
        Equal.trans(List<&2, A>, List.append(&2, A, List.reverse(&2, A, List.append(&2, A, t, ys)), [x]),
          List.append(&2, A, List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, t)), [x]),
          List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, t})),
          Equal.cong(List<&2, A>, List<&2, A>, z => List.append(&2, A, z, [x]),
            List.reverse(&2, A, List.append(&2, A, t, ys)), List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, t)), u.rev.app(A, t, ys)),
          Equal.trans(List<&2, A>, List.append(&2, A, List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, t)), [x]),
            List.append(&2, A, List.reverse(&2, A, ys), List.append(&2, A, List.reverse(&2, A, t), [x])),
            List.append(&2, A, List.reverse(&2, A, ys), List.reverse(&2, A, Con{x, t})),
            u.app.assoc(A, List.reverse(&2, A, ys), List.reverse(&2, A, t), [x]),
            Equal.cong(List<&2, A>, List<&2, A>, z => List.append(&2, A, List.reverse(&2, A, ys), z),
              List.append(&2, A, List.reverse(&2, A, t), [x]), List.reverse(&2, A, Con{x, t}),
              Equal.sym(List<&2, A>, List.reverse(&2, A, Con{x, t}), List.append(&2, A, List.reverse(&2, A, t), [x]), u.rev.cons(A, x, t))))))

def u.rev.rev(-A: Data, xs: List<&2, A>) -> {List.reverse(&2, A, List.reverse(&2, A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +t}:
      Equal.trans(List<&2, A>, List.reverse(&2, A, List.reverse(&2, A, Con{x, t})),
        List.reverse(&2, A, List.append(&2, A, List.reverse(&2, A, t), [x])), Con{x, t},
        Equal.cong(List<&2, A>, List<&2, A>, z => List.reverse(&2, A, z),
          List.reverse(&2, A, Con{x, t}), List.append(&2, A, List.reverse(&2, A, t), [x]), u.rev.cons(A, x, t)),
        Equal.trans(List<&2, A>, List.reverse(&2, A, List.append(&2, A, List.reverse(&2, A, t), [x])),
          Con{x, List.reverse(&2, A, List.reverse(&2, A, t))}, Con{x, t},
          u.rev.app(A, List.reverse(&2, A, t), [x]),
          Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.reverse(&2, A, List.reverse(&2, A, t)), t, u.rev.rev(A, t))))

def u.take.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.take(&2, A, List.append(&2, A, xs, ys), List.length(&2, A, xs)) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}: {==}
        case Con{_, _}: {==}
    case Con{x, +t}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.take(&2, A, List.append(&2, A, t, ys), List.length(&2, A, t)), t, u.take.app(A, t, ys))

def u.take0(xs: List<&2, U32>) -> {List.take(&2, U32, xs, 0n) == Nil{} : List<&2, U32>}:
  match xs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# Fuel potential: u.Fuel(f, D) = 141*f + 140*D
# --------------------------------------------

def u.mul140(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 140n+u.mul140(p)

def u.mul141(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: 141n+u.mul141(p)

def u.Fuel(f: Nat, D: Nat) -> Nat:
  Nat.add(u.mul141(f), u.mul140(D))

def u.mul140.mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(u.mul140(a), u.mul140(b)):
  match a b:
    case 0n _: N.le_zero(u.mul140(b))
    case 1n+p 0n: Empty.absurd(N.Le(140n+u.mul140(p), 0n), h)
    case 1n+p 1n+q: u.mul140.mono(p, q, h)

def u.mul141.mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(u.mul141(a), u.mul141(b)):
  match a b:
    case 0n _: N.le_zero(u.mul141(b))
    case 1n+p 0n: Empty.absurd(N.Le(141n+u.mul141(p), 0n), h)
    case 1n+p 1n+q: u.mul141.mono(p, q, h)

def u.fuel.mono(+f1: Nat, +f2: Nat, +D: Nat, h: N.Le(f1, f2)) -> N.Le(u.Fuel(f1, D), u.Fuel(f2, D)):
  N.add_mono(u.mul141(f1), u.mul141(f2), u.mul140(D), u.mul140(D), u.mul141.mono(f1, f2, h), N.le_refl(u.mul140(D)))

def u.fuel.call(+fp: Nat, +D: Nat) -> {u.Fuel(fp, 1n+D) == 140n+u.Fuel(fp, D) : Nat}:
  CS.shk(u.mul141(fp), 140n, u.mul140(D))

def u.go.le(+k1: Nat, +k2: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +frames: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, +rs: List<&2, U32>, +m2: Wa.Wasm.Memory, +n: Nat,
  h: N.Le(k1, k2), +e: {Wa.Wasm.call.go(k1, ts, fs, frames, mem) == Wa.Wasm.Call.done{rs, m2, n} : Wa.Wasm.Call}) ->
  {Wa.Wasm.call.go(k2, ts, fs, frames, mem) == Wa.Wasm.Call.done{rs, m2, n} : Wa.Wasm.Call}:
  +hm = {(%e : MF.CM(_, Wa.Wasm.call.go(Nat.add(k1, Nat.sub(k2, k1)), ts, fs, frames, mem));
    MF.go.more(k1, Nat.sub(k2, k1), ts, fs, frames, mem)) :
    {Wa.Wasm.Call.done{rs, m2, n} == Wa.Wasm.call.go(Nat.add(k1, Nat.sub(k2, k1)), ts, fs, frames, mem) : Wa.Wasm.Call}}
  Equal.sym(Wa.Wasm.Call, Wa.Wasm.Call.done{rs, m2, n}, Wa.Wasm.call.go(k2, ts, fs, frames, mem),
    Equal.trans(Wa.Wasm.Call, Wa.Wasm.Call.done{rs, m2, n},
      Wa.Wasm.call.go(Nat.add(k1, Nat.sub(k2, k1)), ts, fs, frames, mem),
      Wa.Wasm.call.go(k2, ts, fs, frames, mem), hm,
      Equal.cong(Nat, Wa.Wasm.Call, z => Wa.Wasm.call.go(z, ts, fs, frames, mem), Nat.add(k1, Nat.sub(k2, k1)), k2, u.le.add(k1, k2, h))))

# Module lookups for Cir.module.with
# ----------------------------------

def u.get.func.all(fs: List<&2, Cr.Cir.Func>, +a: Nat, +b: Nat, i: Nat,
  +f: Cr.Cir.Func, e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{f} : Maybe<&2, Cr.Cir.Func>}) ->
  {List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(fs, U32.from_nat(a), U32.from_nat(b)), i) ==
    Some{Cr.Cir.func.compile(f, U32.from_nat(Nat.add(a, i)), U32.from_nat(Nat.add(b, i)))} : Maybe<&2, Wa.Wasm.Func>}:
  match fs:
    case Nil{}:
      Empty.absurd({None{} == Some{Cr.Cir.func.compile(f, U32.from_nat(Nat.add(a, i)), U32.from_nat(Nat.add(b, i)))} : Maybe<&2, Wa.Wasm.Func>},
        V.none.ne.some(Cr.Cir.Func, f, e))
    case Con{+fx, +rest}:
      match i:
        case 0n:
          +ef = V.some.inj(Cr.Cir.Func, fx, f, e)
          +ea = Equal.sym(Nat, Nat.add(a, 0n), a, N.add_zero(a))
          +eb = Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
          (%ef : {Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(b))} == Some{Cr.Cir.func.compile(_, U32.from_nat(Nat.add(a, 0n)), U32.from_nat(Nat.add(b, 0n)))} : Maybe<&2, Wa.Wasm.Func>};
           %ea : {Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(b))} == Some{Cr.Cir.func.compile(fx, U32.from_nat(_), U32.from_nat(Nat.add(b, 0n)))} : Maybe<&2, Wa.Wasm.Func>};
           %eb : {Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(b))} == Some{Cr.Cir.func.compile(fx, U32.from_nat(a), U32.from_nat(_))} : Maybe<&2, Wa.Wasm.Func>}; {==})
        case 1n+(+q):
          +ih = u.get.func.all(rest, 1n+a, 1n+b, q, f, e)
          +ea = Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), N.add_succ_r(a, q))
          +eb = Equal.sym(Nat, Nat.add(b, 1n+q), 1n+Nat.add(b, q), N.add_succ_r(b, q))
          Equal.trans(Maybe<&2, Wa.Wasm.Func>,
            List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(rest, U32.from_nat(1n+a), U32.from_nat(1n+b)), q),
            Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(1n+Nat.add(b, q)))},
            Some{Cr.Cir.func.compile(f, U32.from_nat(Nat.add(a, 1n+q)), U32.from_nat(Nat.add(b, 1n+q)))},
            ih,
            (%ea : {Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(1n+Nat.add(b, q)))} == Some{Cr.Cir.func.compile(f, U32.from_nat(_), U32.from_nat(Nat.add(b, 1n+q)))} : Maybe<&2, Wa.Wasm.Func>};
             %eb : {Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(1n+Nat.add(b, q)))} == Some{Cr.Cir.func.compile(f, U32.from_nat(1n+Nat.add(a, q)), U32.from_nat(_))} : Maybe<&2, Wa.Wasm.Func>}; {==}))

def u.fs.at.fn(+prog0: Cr.Cir.Stmt, +regs0: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +fn: U32, +M: U32,
  +f: Cr.Cir.Func,
  +e: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{f} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M))) ->
  {Wa.Wasm.func.at(M.mod.with.fs(prog0, regs0, funcs, k), U32.add(5, fn)) ==
    Some{Cr.Cir.func.compile(f, U32.from_nat(5n+U32.to_nat(fn)), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), U32.to_nat(fn))))} : Maybe<&2, Wa.Wasm.Func>}:
  +i = U32.to_nat(fn)
  +nf = List.length(&2, Cr.Cir.Func, funcs)
  +hlt = V.get.lt(Cr.Cir.Func, funcs, i, f, e)
  +hi5 = N.le_trans(5n+i, 5n+nf, U32.to_nat(M), N.weaken(i, nf, hlt),
    N.le_trans(5n+nf, 5n+Nat.double(nf), U32.to_nat(M), V.le.double(nf), bn))
  +eadd = Equal.trans(U32, U32.add(5, fn), U32.add(5, U32.from_nat(i)), U32.from_nat(5n+i),
    Equal.cong(U32, U32, z => U32.add(5, z), fn, U32.from_nat(i), Equal.sym(U32, U32.from_nat(i), fn, Z.from.to(fn))),
    V.add5(i))
  +ebti = Equal.trans(U32, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), U32.add(5, U32.from_nat(nf)), U32.from_nat(5n+nf),
    Equal.cong(U32, U32, z => U32.add(5, z), Cr.Wasm.encode.len(Cr.Cir.Func, funcs), U32.from_nat(nf), V.len.from(Cr.Cir.Func, funcs)),
    V.add5(nf))
  +fs = M.mod.with.fs(prog0, regs0, funcs, k)
  %Equal.sym(U32, U32.add(5, fn), U32.from_nat(5n+i), eadd) :
    {Wa.Wasm.func.at(fs, _) == Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(nf, i)))} : Maybe<&2, Wa.Wasm.Func>}
  Equal.trans(Maybe<&2, Wa.Wasm.Func>,
    Wa.Wasm.func.at(fs, U32.from_nat(5n+i)),
    List.get(&2, Wa.Wasm.Func, fs, 5n+i),
    Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(nf, i)))},
    V.func.at.get(fs, 5n+i, M, hi5),
    (%Equal.sym(U32, U32.add(5, Cr.Wasm.encode.len(Cr.Cir.Func, funcs)), U32.from_nat(5n+nf), ebti) :
      {List.get(&2, Wa.Wasm.Func, Cr.Cir.func.all(funcs, 5, _), i) == Some{Cr.Cir.func.compile(f, U32.from_nat(5n+i), U32.from_nat(5n+Nat.add(nf, i)))} : Maybe<&2, Wa.Wasm.Func>};
     u.get.func.all(funcs, 5n, 5n+nf, i, f, e)))

def u.blocktype.fn(+funcs: List<&2, Cr.Cir.Func>, +i: Nat, +M: U32,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +e: {List.get(&2, Cr.Cir.Func, funcs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +bn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  q: Nat, eq: {List.length(&2, Cr.Cir.Expr, ret) == q : Nat}) ->
  {Wa.Wasm.blocktype(M.mod.with.ts(funcs), Cr.Cir.func.blocktype(q, U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), i)))) ==
    Some{Wa.Wasm.Type{0n, q}} : Maybe<&2, Wa.Wasm.Type>}:
  match q:
    case 0n: {==}
    case 1n: {==}
    case 2n+(+r):
      Equal.trans(Maybe<&2, Wa.Wasm.Type>,
        Wa.Wasm.type.at(M.mod.with.ts(funcs), U32.from_nat(5n+Nat.add(List.length(&2, Cr.Cir.Func, funcs), i))),
        Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, ret)}},
        Some{Wa.Wasm.Type{0n, 2n+r}},
        V.ts.at.blk(funcs, i, M, p, fregs, body, ret, oom, e, bn),
        Equal.cong(Nat, Maybe<&2, Wa.Wasm.Type>, z => Some{Wa.Wasm.Type{0n, z}}, List.length(&2, Cr.Cir.Expr, ret), 2n+r, eq))

def u.get.ok.func(+all_fs: List<&2, Cr.Cir.Func>, fs: List<&2, Cr.Cir.Func>, i: Nat, +f: Cr.Cir.Func,
  +hok: {V.ok.funcs(all_fs, fs) == True{} : Bool},
  e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{f} : Maybe<&2, Cr.Cir.Func>}) -> {V.ok.func(all_fs, f) == True{} : Bool}:
  match fs:
    case Nil{}: Empty.absurd({V.ok.func(all_fs, f) == True{} : Bool}, V.none.ne.some(Cr.Cir.Func, f, e))
    case Con{+fx, +rest}:
      match i:
        case 0n:
          %V.some.inj(Cr.Cir.Func, fx, f, e) : {V.ok.func(all_fs, _) == True{} : Bool}
          u.and.l(V.ok.func(all_fs, fx), V.ok.funcs(all_fs, rest), hok)
        case 1n+q:
          u.get.ok.func(all_fs, rest, q, f, u.and.r(V.ok.func(all_fs, fx), V.ok.funcs(all_fs, rest), hok), e)

def u.fn.oom_len(fn: Cr.Cir.Func) -> Nat:
  match fn: case Cr.Cir.Func{_, _, _, _, oo}: List.length(&2, U32, oo)

def u.fn.regs(fn: Cr.Cir.Func) -> Nat:
  match fn: case Cr.Cir.Func{_, r, _, _, _}: r

def u.fn.ns(fn: Cr.Cir.Func) -> Nat:
  match fn: case Cr.Cir.Func{_, _, b, _, _}: CS.NS(b)

def u.get.oom.le(fs: List<&2, Cr.Cir.Func>, i: Nat,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  ho: CS.OomsOk(fs),
  e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>}) ->
  N.Le(List.length(&2, U32, oom), 60n):
  match fs i:
    case Nil{} _: Empty.absurd(N.Le(List.length(&2, U32, oom), 60n), V.none.ne.some(Cr.Cir.Func, Cr.Cir.Func{p, fregs, body, ret, oom}, e))
    case Con{Cr.Cir.Func{+px, +rx, +bx, +retx, +ox}, rest} 0n:
      (h1, _) = ho
      +ef = V.some.inj(Cr.Cir.Func, Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
      +eo = Equal.cong(Cr.Cir.Func, Nat, fn => u.fn.oom_len(fn),
        Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, ef)
      N.le_rw_l(List.length(&2, U32, ox), List.length(&2, U32, oom), 60n, eo, h1)
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest} 1n+q:
      (_, hr) = ho
      u.get.oom.le(rest, q, p, fregs, body, ret, oom, hr, e)

def u.get.fregs.le(fs: List<&2, Cr.Cir.Func>, +M: U32, i: Nat,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  hf: V.funcs.le(fs, M),
  e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>}) ->
  N.Le(fregs, U32.to_nat(M)):
  match fs i:
    case Nil{} _: Empty.absurd(N.Le(fregs, U32.to_nat(M)), V.none.ne.some(Cr.Cir.Func, Cr.Cir.Func{p, fregs, body, ret, oom}, e))
    case Con{Cr.Cir.Func{+px, +rx, +bx, +retx, +ox}, rest} 0n:
      (h1, _) = hf
      +ef = V.some.inj(Cr.Cir.Func, Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
      +er = Equal.cong(Cr.Cir.Func, Nat, fn => u.fn.regs(fn),
        Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, ef)
      N.le_rw_l(rx, fregs, U32.to_nat(M), er, h1)
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest} 1n+q:
      (_, hr) = hf
      u.get.fregs.le(rest, M, q, p, fregs, body, ret, oom, hr, e)

def u.get.ns.le(fs: List<&2, Cr.Cir.Func>, +B: Nat, i: Nat,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +hB: N.Le(CS.NFs(fs), B),
  e: {List.get(&2, Cr.Cir.Func, fs, i) == Some{Cr.Cir.Func{p, fregs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>}) ->
  N.Le(CS.NS(body), B):
  match fs:
    case Nil{}: Empty.absurd(N.Le(CS.NS(body), B), V.none.ne.some(Cr.Cir.Func, Cr.Cir.Func{p, fregs, body, ret, oom}, e))
    case Con{Cr.Cir.Func{+px, +rx, +bx, +retx, +ox}, +rest}:
      match i:
        case 0n:
          +ef = V.some.inj(Cr.Cir.Func, Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, e)
          +eb = Equal.cong(Cr.Cir.Func, Nat, fn => u.fn.ns(fn),
            Cr.Cir.Func{px, rx, bx, retx, ox}, Cr.Cir.Func{p, fregs, body, ret, oom}, ef)
          +h1 = N.le_trans(CS.NS(bx), Nat.add(CS.NS(bx), CS.NEs(retx)), B, N.le_add_r(CS.NS(bx), CS.NEs(retx)),
            N.weaken(Nat.add(CS.NS(bx), CS.NEs(retx)), B,
              N.le_trans(CS.NF(Cr.Cir.Func{px, rx, bx, retx, ox}), Nat.add(CS.NF(Cr.Cir.Func{px, rx, bx, retx, ox}), CS.NFs(rest)), B,
                N.le_add_r(CS.NF(Cr.Cir.Func{px, rx, bx, retx, ox}), CS.NFs(rest)), hB)))
          N.le_rw_l(CS.NS(bx), CS.NS(body), B, eb, h1)
        case 1n+q:
          u.get.ns.le(rest, B, q, p, fregs, body, ret, oom,
            N.le_trans(CS.NFs(rest), Nat.add(CS.NF(Cr.Cir.Func{px, rx, bx, retx, ox}), CS.NFs(rest)), B,
              N.le_add_l(CS.NF(Cr.Cir.Func{px, rx, bx, retx, ox}), CS.NFs(rest)), hB), e)

# 1-step synchronization between [] and gs on multi-frame Wasm.step
# -----------------------------------------------------------------

def u.call.is.done(c: Wa.Wasm.Call) -> Data:
  match c:
    case Wa.Wasm.Call.done{_, _, _}: Unit
    case _: Empty

def u.call.done.inj(c: Wa.Wasm.Call, -rs: List<&2, U32>, -m: Wa.Wasm.Memory, -n: Nat,
  e: {c == Wa.Wasm.Call.done{rs, m, n} : Wa.Wasm.Call}) -> u.call.is.done(c):
  %Equal.sym(Wa.Wasm.Call, c, Wa.Wasm.Call.done{rs, m, n}, e) : u.call.is.done(_)
  Unit{}

def u.done.rs(c: Wa.Wasm.Call) -> List<&2, U32>:
  match c:
    case Wa.Wasm.Call.done{rs, _, _}: rs
    case _: []

def u.done.mem(c: Wa.Wasm.Call) -> Wa.Wasm.Memory:
  match c:
    case Wa.Wasm.Call.done{_, m, _}: m
    case _: Wa.Wasm.Memory{0, 0, [], Wa.Wasm.Bytes.zero{}}

def u.done.steps(c: Wa.Wasm.Call) -> Nat:
  match c:
    case Wa.Wasm.Call.done{_, _, n}: n
    case _: 0n

def u.call.plus.inv(c: Wa.Wasm.Call, +rs: List<&2, U32>, +m: Wa.Wasm.Memory, +n: Nat,
  +e: {Wa.Wasm.call.plus(c) == Wa.Wasm.Call.done{rs, m, n} : Wa.Wasm.Call}) ->
  S.EX(k => S.P2({c == Wa.Wasm.Call.done{rs, m, k} : Wa.Wasm.Call}, {1n+k == n : Nat})):
  match c:
    case Wa.Wasm.Call.done{+rs1, +m1, +k}:
      +ers = Equal.cong(Wa.Wasm.Call, List<&2, U32>, z => u.done.rs(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      +en = Equal.cong(Wa.Wasm.Call, Nat, z => u.done.steps(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      (k, ((%ers : {Wa.Wasm.Call.done{rs1, m1, k} == Wa.Wasm.Call.done{_, m, k} : Wa.Wasm.Call};
            %em : {Wa.Wasm.Call.done{rs1, m1, k} == Wa.Wasm.Call.done{rs1, _, k} : Wa.Wasm.Call}; {==}), en))
    case Wa.Wasm.Call.trap{+m1}:
      Empty.absurd(S.EX(k => S.P2({Wa.Wasm.Call.trap{m1} == Wa.Wasm.Call.done{rs, m, k} : Wa.Wasm.Call}, {1n+k == n : Nat})),
        u.call.done.inj(Wa.Wasm.Call.trap{m1}, rs, m, n, e))
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd(S.EX(k => S.P2({Wa.Wasm.Call.not_done{} == Wa.Wasm.Call.done{rs, m, k} : Wa.Wasm.Call}, {1n+k == n : Nat})),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, m, n, e))

def u.mem.p(m: Wa.Wasm.Memory) -> U32:
  match m: case Wa.Wasm.Memory{p, _, _, _}: p

def u.mem.lim(m: Wa.Wasm.Memory) -> U32:
  match m: case Wa.Wasm.Memory{_, lim, _, _}: lim

def u.mem.gs(m: Wa.Wasm.Memory) -> List<&2, Bool>:
  match m: case Wa.Wasm.Memory{_, _, g, _}: g

def u.mem.B(m: Wa.Wasm.Memory) -> Wa.Wasm.Bytes:
  match m: case Wa.Wasm.Memory{_, _, _, B}: B

def u.SyncOf(s0: Wa.Wasm.Step, +s1: Wa.Wasm.Step, +gs: List<&2, Bool>) -> Data:
  match s0:
    case Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, gs0, B2}}:
      S.P2({gs0 == [] : List<&2, Bool>}, {s1 == Wa.Wasm.Step.done{rs, Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step})
    case Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, gs0, B2}}:
      S.P2({gs0 == [] : List<&2, Bool>}, {s1 == Wa.Wasm.Step.trap{Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step})
    case Wa.Wasm.Step.next{fr2, Wa.Wasm.Memory{p2, lim2, gs0, B2}}:
      S.P2({gs0 == [] : List<&2, Bool>}, {s1 == Wa.Wasm.Step.next{fr2, Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step})
    case Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p2, lim2, gs0, B2}}:
      S.P2({gs0 == [] : List<&2, Bool>}, {s1 == Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p2, lim2, gs, B2}} : Wa.Wasm.Step})

def u.Refused(+fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +s1: Wa.Wasm.Step) -> Data:
  Sigma<&2, &2, List<&2, Wa.Wasm.Instr>, rest =>
  Sigma<&2, &2, List<&2, Wa.Wasm.Label>, labels =>
  Sigma<&2, &2, Nat, results =>
  Sigma<&2, &2, U32, d =>
  Sigma<&2, &2, List<&2, U32>, s =>
  Sigma<&2, &2, List<&2, U32>, locals =>
    S.P2({fr == Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals} : Wa.Wasm.Frame},
    S.P2({Wa.Wasm.grants(gs) == False{} : Bool},
      {s1 == Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals},
        Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step}))>>>>>>

def u.StepSync(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) -> Data:
  +s0 = Wa.Wasm.step(ts, fns, fr, Wa.Wasm.Memory{p, lim, [], B})
  +s1 = Wa.Wasm.step(ts, fns, fr, Wa.Wasm.Memory{p, lim, gs, B})
  S.OR(S.EX(k0 => u.SyncOf(s0, s1, S.Drop(k0, gs))), u.Refused(fr, p, lim, gs, B, s1))

def u.step.sync.br(ls: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.br(ls, results, stack, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.br(ls, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match ls:
    case Nil{}: ({==}, {==})
    case Con{Wa.Wasm.Label{n, loop, after, h}, outer}:
      match loop:
        case None{}: ({==}, {==})
        case Some{body}: ({==}, {==})

def u.step.sync.br_if.if(zero: Bool, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.br_if.if(zero, l, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match zero:
    case True{}: ({==}, {==})
    case False{}: u.step.sync.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, p, lim, gs, B)

def u.step.sync.peeked(pk: Wa.Wasm.Peek<U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>) ->
  u.SyncOf(Wa.Wasm.step.peeked(pk, p, lim, [], rest, labels, results, s, locals),
    Wa.Wasm.step.peeked(pk, p, lim, gs, rest, labels, results, s, locals), gs):
  match pk:
    case Wa.Wasm.Peek{_, _}: ({==}, {==})

def u.step.sync.loaded(ok: Bool, wide: Bool, +ea: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match ok:
    case False{}: ({==}, {==})
    case True{}: u.step.sync.peeked(Wa.Wasm.load.of(wide, B, ea), p, lim, gs, rest, labels, results, s, locals)

def u.step.sync.stored(ok: Bool, wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match ok:
    case False{}: ({==}, {==})
    case True{}: ({==}, {==})

def u.step.sync.block(t: Maybe<&2, Wa.Wasm.Type>, loop: Maybe<&2, List<&2, Wa.Wasm.Instr>>, body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.block(t, loop, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.block(t, loop, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match t:
    case None{}: ({==}, {==})
    case Some{Wa.Wasm.Type{_, _}}: ({==}, {==})

def u.step.sync.call.of(t: Maybe<&2, Wa.Wasm.Type>, +n: Nat, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.call.of(t, n, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.call.of(t, n, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match t:
    case None{}: ({==}, {==})
    case Some{Wa.Wasm.Type{_, _}}: ({==}, {==})

def u.step.sync.call(+ts: List<&2, Wa.Wasm.Type>, f: Maybe<&2, Wa.Wasm.Func>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.SyncOf(Wa.Wasm.step.call(ts, f, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, [], B}),
    Wa.Wasm.step.call(ts, f, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B}), gs):
  match f:
    case None{}: ({==}, {==})
    case Some{Wa.Wasm.Func{tx, n, body}}:
      u.step.sync.call.of(Wa.Wasm.type.at(ts, tx), n, body, rest, labels, results, stack, locals, p, lim, gs, B)

def u.step.sync.within.go(in: Bool, gr: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>, +locals: List<&2, U32>,
  +egr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  S.OR(
    S.EX(k0 => u.SyncOf(
      Wa.Wasm.step.within(in, p, n, lim, [], B, rest, labels, results, s, locals),
      Wa.Wasm.step.within(in, p, n, lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
    u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
      Wa.Wasm.step.within(in, p, n, lim, gs, B, rest, labels, results, s, locals))):
  match in gr:
    case False{} _: Inl{(0n, ({==}, {==}))}
    case True{} True{}:
      Inl{(1n, ({==}, (%Equal.sym(Bool, Wa.Wasm.grants(gs), True{}, egr) :
        {Wa.Wasm.step.grown(_, p, n, lim, List.drop(&2, Bool, gs, 1n), B, rest, labels, results, s, locals) ==
          Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{p, s}, locals}, Wa.Wasm.Memory{n, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step}; {==})))}
    case True{} False{}:
      Inr{(rest, (labels, (results, (d, (s, (locals, ({==}, (egr,
        (%Equal.sym(Bool, Wa.Wasm.grants(gs), False{}, egr) :
          {Wa.Wasm.step.grown(_, p, n, lim, List.drop(&2, Bool, gs, 1n), B, rest, labels, results, s, locals) ==
            Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, List.drop(&2, Bool, gs, 1n), B}} : Wa.Wasm.Step}; {==})))))))))}

def u.step.sync.within(+in: Bool, +gr: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +d: U32, +s: List<&2, U32>, +locals: List<&2, U32>,
  +ein: {Bool.and(U32.is_ge(n, p), U32.is_le(n, lim)) == in : Bool},
  +en: {U32.add(p, d) == n : U32},
  +egr: {Wa.Wasm.grants(gs) == gr : Bool}) ->
  S.OR(
    S.EX(k0 => u.SyncOf(
      Wa.Wasm.step.within(Bool.and(U32.is_ge(U32.add(p, d), p), U32.is_le(U32.add(p, d), lim)), p, U32.add(p, d), lim, [], B, rest, labels, results, s, locals),
      Wa.Wasm.step.within(Bool.and(U32.is_ge(U32.add(p, d), p), U32.is_le(U32.add(p, d), lim)), p, U32.add(p, d), lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
    u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
      Wa.Wasm.step.within(Bool.and(U32.is_ge(U32.add(p, d), p), U32.is_le(U32.add(p, d), lim)), p, U32.add(p, d), lim, gs, B, rest, labels, results, s, locals))):
  %Equal.sym(U32, U32.add(p, d), n, en) :
    S.OR(
      S.EX(k0 => u.SyncOf(
        Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, [], B, rest, labels, results, s, locals),
        Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
      u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
        Wa.Wasm.step.within(Bool.and(U32.is_ge(_, p), U32.is_le(_, lim)), p, _, lim, gs, B, rest, labels, results, s, locals)))
  %Equal.sym(Bool, Bool.and(U32.is_ge(n, p), U32.is_le(n, lim)), in, ein) :
    S.OR(
      S.EX(k0 => u.SyncOf(
        Wa.Wasm.step.within(_, p, n, lim, [], B, rest, labels, results, s, locals),
        Wa.Wasm.step.within(_, p, n, lim, gs, B, rest, labels, results, s, locals), S.Drop(k0, gs))),
      u.Refused(Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{d, s}, locals}, p, lim, gs, B,
        Wa.Wasm.step.within(_, p, n, lim, gs, B, rest, labels, results, s, locals)))
  u.step.sync.within.go(in, gr, p, n, lim, gs, B, rest, labels, results, d, s, locals, egr)

def u.step.sync(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepSync(ts, fns, fr, p, lim, gs, B):
  match fr:
    case Wa.Wasm.Frame{code, +labels, +results, +stack, +locals}:
      match code:
        case Nil{}:
          match labels:
            case Nil{}: Inl{(0n, ({==}, {==}))}
            case Con{Wa.Wasm.Label{_, _, _, _}, _}: Inl{(0n, ({==}, {==}))}
        case Con{x, +rest}:
          match x:
            case Wa.Wasm.Instr.const{_}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.local_get{_}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.local_set{_}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{_, _}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.local_tee{_}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{_, _}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.op{_}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{_, Nil{}}: Inl{(0n, ({==}, {==}))}
                case Con{_, Con{_, _}}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.eqz{}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{_, _}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.load{+o}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{+a, +s}: Inl{(0n, u.step.sync.loaded(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.load8_u{+o}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{+a, +s}: Inl{(0n, u.step.sync.loaded(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.store{+o}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{_, Nil{}}: Inl{(0n, ({==}, {==}))}
                case Con{+v, Con{+a, +s}}: Inl{(0n, u.step.sync.stored(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.store8{+o}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{_, Nil{}}: Inl{(0n, ({==}, {==}))}
                case Con{+v, Con{+a, +s}}: Inl{(0n, u.step.sync.stored(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.memory_size{}: Inl{(0n, ({==}, {==}))}
            case Wa.Wasm.Instr.memory_grow{}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{+d, +s}:
                  u.step.sync.within(Bool.and(U32.is_ge(U32.add(p, d), p), U32.is_le(U32.add(p, d), lim)), Wa.Wasm.grants(gs),
                    p, U32.add(p, d), lim, gs, B, rest, labels, results, d, s, locals, {==}, {==}, {==})
            case Wa.Wasm.Instr.block{+bt, +body}:
              Inl{(0n, u.step.sync.block(Wa.Wasm.blocktype(ts, bt), None{}, body, rest, labels, results, stack, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.loop{+bt, +body}:
              Inl{(0n, u.step.sync.block(Wa.Wasm.blocktype(ts, bt), Some{body}, body, rest, labels, results, stack, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.br{+l}:
              Inl{(0n, u.step.sync.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.br_if{+l}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{+c, +s}: Inl{(0n, u.step.sync.br_if.if(U32.is_zero(c), l, rest, labels, results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.br_table{+ls, +d}:
              match stack:
                case Nil{}: Inl{(0n, ({==}, {==}))}
                case Con{+i, +s}: Inl{(0n, u.step.sync.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(Wa.Wasm.br_table.target(ls, i, d))), results, s, locals, p, lim, gs, B))}
            case Wa.Wasm.Instr.call{+idx}:
              Inl{(0n, u.step.sync.call(ts, Wa.Wasm.func.at(fns, idx), rest, labels, results, stack, locals, p, lim, gs, B))}

# Module well-formedness bundle & frame invariants (all in Data)
# --------------------------------------------------------------

# Module-level bounds needed for u.lockstep (M, MD kept as variables so no U32.to_nat is expanded)
def u.MOk(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32) -> Data:
  S.P2({V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  S.P2({V.ok.funcs(funcs, funcs) == True{} : Bool},
  S.P2(CS.OomsOk(funcs),
  S.P2(N.Le(8n+regs, U32.to_nat(M)),
  S.P2(V.funcs.le(funcs, M),
  S.P2(N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  S.P2({1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
       N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n)))))))))

def u.d20.ge4.go(+a: Nat, e: {a == N.D(2n, 1n) : Nat}) -> N.Le(a, N.D(20n, 1n)):
  N.le_rw_r(a, N.D(18n, a), N.D(20n, 1n),
    Equal.trans(Nat, N.D(18n, a), N.D(18n, N.D(2n, 1n)), N.D(20n, 1n),
      Equal.cong(Nat, Nat, z => N.D(18n, z), a, N.D(2n, 1n), e),
      N.D_add(18n, 2n, 20n, 1n, {==})),
    CS.D.ge(18n, a))

def u.p20.max.go(+X: Nat, +Y: Nat, +W: Nat, +MD: U32,
  +eY: {N.D(11n, X) == Y : Nat}, +eW: {N.D(1n, Y) == W : Nat},
  +vMD: {1n+U32.to_nat(MD) == W : Nat}, +h4: N.Le(4n, X), +h1: N.Le(1n, Y)) ->
  N.Le(4n+X, U32.to_nat(MD)):
  +h2X = N.le_rw_r(4n+X, Nat.add(X, X), Nat.double(X), V.add.self_double(X), Z.le.add_r(4n, X, X, h4))
  +hXY = N.le_trans(4n+X, Nat.double(X), Y, h2X,
    N.le_rw_r(Nat.double(X), N.D(10n, N.D(1n, X)), Y,
      Equal.trans(Nat, N.D(10n, N.D(1n, X)), N.D(11n, X), Y, N.D_add(10n, 1n, 11n, X, {==}), eY),
      CS.D.ge(10n, Nat.double(X))))
  +hYMD = N.le_rw_r(1n+Y, Nat.double(Y), 1n+U32.to_nat(MD),
    Equal.trans(Nat, Nat.double(Y), W, 1n+U32.to_nat(MD), eW, Equal.sym(Nat, 1n+U32.to_nat(MD), W, vMD)),
    N.le_rw_r(1n+Y, Nat.add(Y, Y), Nat.double(Y), V.add.self_double(Y), Z.le.add_r(1n, Y, Y, h1)))
  N.le_trans(4n+X, Y, U32.to_nat(MD), hXY, hYMD)

def u.p20.max(+MD: U32, +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat}) -> N.Le(Nat.add(4n, N.D(20n, 1n)), U32.to_nat(MD)):
  u.p20.max.go(N.D(20n, 1n), N.D(31n, 1n), N.D(32n, 1n), MD,
    N.D_add(11n, 20n, 31n, 1n, {==}), N.D_add(1n, 31n, 32n, 1n, {==}), vMD,
    u.d20.ge4.go(4n, {==}), CS.D.ge(31n, 1n))

# Infallible callee: func 4 (Cir.fn.release) or helper 5+fn with oom == []
def u.IsInfallible(+funcs: List<&2, Cr.Cir.Func>, +idx: U32) -> Data:
  S.OR({idx == 4 : U32},
    u.EXU(fn =>
      Sigma<&2, &2, Nat, p =>
      Sigma<&2, &2, Nat, fregs =>
      Sigma<&2, &2, Cr.Cir.Stmt, body =>
      Sigma<&2, &2, List<&2, Cr.Cir.Expr>, ret =>
        S.P2({idx == U32.add(5, fn) : U32},
          {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, Nil{}}} : Maybe<&2, Cr.Cir.Func>})>>>>))

# NoGrow code: contains no memory_grow and only calls infallible callees
def u.NoGrow(+funcs: List<&2, Cr.Cir.Func>, xs: List<&2, Wa.Wasm.Instr>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}: Empty
        case Wa.Wasm.Instr.block{_, body}: S.P2(u.NoGrow(funcs, body), u.NoGrow(funcs, rest))
        case Wa.Wasm.Instr.loop{_, body}: S.P2(u.NoGrow(funcs, body), u.NoGrow(funcs, rest))
        case Wa.Wasm.Instr.call{idx}: S.P2(u.IsInfallible(funcs, idx), u.NoGrow(funcs, rest))
        case _: u.NoGrow(funcs, rest)

def u.NoGrowOpt(+funcs: List<&2, Cr.Cir.Func>, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>) -> Data:
  match lp:
    case None{}: Unit
    case Some{body}: u.NoGrow(funcs, body)

def u.NoGrowLabs(+funcs: List<&2, Cr.Cir.Func>, ls: List<&2, Wa.Wasm.Label>) -> Data:
  match ls:
    case Nil{}: Unit
    case Con{Wa.Wasm.Label{_, lp, af, _}, outer}:
      S.P2(u.NoGrow(funcs, af), S.P2(u.NoGrowOpt(funcs, lp), u.NoGrowLabs(funcs, outer)))

# Cir.fn.alloc code and labels
def u.FnAllocCode(xs: List<&2, Wa.Wasm.Instr>, +d: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}:
          S.P2({d == 1n : Nat},
            {rest == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0},
              Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>})
        case Wa.Wasm.Instr.call{_}: Empty
        case Wa.Wasm.Instr.loop{_, _}: Empty
        case Wa.Wasm.Instr.block{bt, body}:
          S.P2({bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype}, S.P2(u.FnAllocCode(body, 1n+d), u.FnAllocCode(rest, d)))
        case _: u.FnAllocCode(rest, d)

def u.FnAllocLabs(d: Nat, ls: List<&2, Wa.Wasm.Label>) -> Data:
  match d ls:
    case 0n Con{Wa.Wasm.Label{n, lp, af, _}, Nil{}}:
      S.P2({n == 1n : Nat}, S.P2({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}, {af == Nil{} : List<&2, Wa.Wasm.Instr>}))
    case 1n+p Con{Wa.Wasm.Label{_, lp, af, _}, outer}:
      S.P2({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}, S.P2(u.FnAllocCode(af, p), u.FnAllocLabs(p, outer)))
    case _ _: Empty

# Cir.fn.make code and labels
def u.FnMakeCode(xs: List<&2, Wa.Wasm.Instr>, +d: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}: Empty
        case Wa.Wasm.Instr.loop{_, _}: Empty
        case Wa.Wasm.Instr.call{idx}:
          S.P2({idx == 2 : U32}, S.P2({d == 1n : Nat},
            {rest == [Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0},
              Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>}))
        case Wa.Wasm.Instr.block{bt, body}:
          S.P2({bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype}, S.P2(u.FnMakeCode(body, 1n+d), u.FnMakeCode(rest, d)))
        case _: u.FnMakeCode(rest, d)

def u.FnMakeLabs(d: Nat, ls: List<&2, Wa.Wasm.Label>) -> Data:
  match d ls:
    case 0n Con{Wa.Wasm.Label{n, lp, af, _}, Nil{}}:
      S.P2({n == 1n : Nat}, S.P2({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}, {af == Nil{} : List<&2, Wa.Wasm.Instr>}))
    case 1n+p Con{Wa.Wasm.Label{_, lp, af, _}, outer}:
      S.P2({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}, S.P2(u.FnMakeCode(af, p), u.FnMakeLabs(p, outer)))
    case _ _: Empty

# Fallible call continuation: pops(base, Con{r0, rrest}, check_oom(l.of(base, r0), oom, d, acc))
def u.OomCont(+base: U32, +baseN: Nat, +oom: List<&2, U32>, +d: Nat, +regs: Nat, +q: Nat, +rest: List<&2, Wa.Wasm.Instr>) -> Data:
  Sigma<&2, &2, Nat, r0 =>
  Sigma<&2, &2, List<&2, Nat>, rrest =>
  Sigma<&2, &2, List<&2, Wa.Wasm.Instr>, acc =>
    S.P2(N.Le(1n+r0, regs),
    S.P2({U32.to_nat(Cr.Cir.l.of(base, r0)) == Nat.add(baseN, r0) : Nat},
    S.P2({1n+List.length(&2, Nat, rrest) == q : Nat},
    S.P2({U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
      {rest == Cr.Cir.code.pops(base, Con{r0, rrest}, Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r0), oom, d, acc)) : List<&2, Wa.Wasm.Instr>}))))>>>

# Fallible call targets: func 2 (alloc), func 3 (make), or fallible helper 5+fn
def u.FallibleTarget(+funcs: List<&2, Cr.Cir.Func>, +h: Nat, +idx: U32, +q: Nat) -> Data:
  S.OR(S.P2({idx == 2 : U32}, {q == 1n : Nat}),
  S.OR(S.P2({idx == 3 : U32}, S.P2({q == 1n : Nat}, N.Le(4n, h))),
    u.EXU(fn =>
      Sigma<&2, &2, Nat, p =>
      Sigma<&2, &2, Nat, fregs =>
      Sigma<&2, &2, Cr.Cir.Stmt, body =>
      Sigma<&2, &2, List<&2, Cr.Cir.Expr>, ret =>
      Sigma<&2, &2, List<&2, U32>, orest =>
        S.P2({idx == U32.add(5, fn) : U32},
        S.P2({List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, Con{0, orest}}} : Maybe<&2, Cr.Cir.Func>},
        S.P2({1n+List.length(&2, U32, orest) == q : Nat},
        S.P2({List.length(&2, Cr.Cir.Expr, ret) == q : Nat},
        S.P2(N.Le(p, h), N.Le(q, 60n))))))>>>>>)))

# CodeOk for run (base=8, baseN=8n, oom=[]) and fallible helper funcs (base=0, baseN=0n, oom=Con{0, orest})
def u.CodeOk(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat, xs: List<&2, Wa.Wasm.Instr>, +d: Nat, +h: Nat) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.const{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 1n+h)
        case Wa.Wasm.Instr.local_get{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 1n+h)
        case Wa.Wasm.Instr.memory_size{}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 1n+h)
        case Wa.Wasm.Instr.local_set{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, Nat.sub(h, 1n))
        case Wa.Wasm.Instr.br_if{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, Nat.sub(h, 1n))
        case Wa.Wasm.Instr.local_tee{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, h)
        case Wa.Wasm.Instr.eqz{}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, h)
        case Wa.Wasm.Instr.load{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, h)
        case Wa.Wasm.Instr.load8_u{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, h)
        case Wa.Wasm.Instr.op{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, Nat.sub(h, 1n))
        case Wa.Wasm.Instr.store{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, Nat.sub(h, 2n))
        case Wa.Wasm.Instr.store8{_}: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, Nat.sub(h, 2n))
        case Wa.Wasm.Instr.br{_}: Unit
        case Wa.Wasm.Instr.br_table{_, _}: Unit
        case Wa.Wasm.Instr.block{bt, body}:
          S.P2({bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype},
            S.P2(u.CodeOk(funcs, base, baseN, oom, regs, body, 1n+d, 0n), u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 0n)))
        case Wa.Wasm.Instr.loop{bt, body}:
          S.P2({bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype},
            S.P2(u.CodeOk(funcs, base, baseN, oom, regs, body, 1n+d, 0n), u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 0n)))
        case Wa.Wasm.Instr.memory_grow{}:
          S.P2({base == 8 : U32}, S.P2({oom == Nil{} : List<&2, U32>},
            u.EXU(b0 => u.EXU(br_l => S.P2({U32.to_nat(br_l) == 1n+d : Nat},
              {rest == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
                Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>})))))
        case Wa.Wasm.Instr.call{idx}:
          S.OR(S.P2(u.IsInfallible(funcs, idx), u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 0n)),
            S.EX(q => S.P2(u.FallibleTarget(funcs, h, idx, q), S.P2(u.OomCont(base, baseN, oom, d, regs, q, rest), u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 0n)))))

def u.CodeOkOpt(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat, lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +d: Nat) -> Data:
  match lp:
    case None{}: Unit
    case Some{body}: u.CodeOk(funcs, base, baseN, oom, regs, body, d, 0n)

# Outer block label: for run (oom = []), arity 0 & after = [local_get 2]; for helper (oom = Con{0, orest}), arity |oom| & after = []
def u.OuterLab(oom: List<&2, U32>, +n: Nat, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>) -> Data:
  match oom:
    case Nil{}: S.P2({n == 0n : Nat}, S.P2({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}, {af == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>}))
    case Con{_, rest}: S.P2({n == 1n+List.length(&2, U32, rest) : Nat}, S.P2({lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}, {af == Nil{} : List<&2, Wa.Wasm.Instr>}))

def u.InLabs(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat, d: Nat, ls: List<&2, Wa.Wasm.Label>) -> Data:
  match d ls:
    case 0n Con{Wa.Wasm.Label{n, lp, af, _}, Nil{}}:
      u.OuterLab(oom, n, lp, af)
    case 1n+p Con{Wa.Wasm.Label{_, lp, af, _}, outer}:
      S.P2(u.CodeOk(funcs, base, baseN, oom, regs, af, p, 0n), S.P2(u.CodeOkOpt(funcs, base, baseN, oom, regs, lp, 1n+p), u.InLabs(funcs, base, baseN, oom, regs, p, outer)))
    case _ _: Empty

# Preamble of Cir.run before entering prog's block
def u.RunPreCode(+funcs: List<&2, Cr.Cir.Func>, +regs: Nat, xs: List<&2, Wa.Wasm.Instr>) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.memory_grow{}: Empty
        case Wa.Wasm.Instr.call{_}: Empty
        case Wa.Wasm.Instr.loop{_, _}: Empty
        case Wa.Wasm.Instr.block{bt, body}:
          S.P2({bt == Wa.Wasm.Blocktype.empty{} : Wa.Wasm.Blocktype},
            S.P2({rest == [Wa.Wasm.Instr.local_get{2}] : List<&2, Wa.Wasm.Instr>}, u.CodeOk(funcs, 8, 8n, Nil{}, regs, body, 0n, 0n)))
        case _: u.RunPreCode(funcs, regs, rest)

# Body frame metadata: either run (base=8, oom=[], res=1, baseN=8) or fallible helper (base=0, oom=Con{0, orest}, res=|oom|<=60, baseN=0)
def u.BodyKind(+base: U32, +baseN: Nat, oom: List<&2, U32>, +res: Nat) -> Data:
  match oom:
    case Nil{}:
      S.P2({base == 8 : U32}, S.P2({baseN == 8n : Nat}, {res == 1n : Nat}))
    case Con{v0, rest}:
      S.P2({v0 == 0 : U32}, S.P2({base == 0 : U32}, S.P2({baseN == 0n : Nat},
        S.P2({res == 1n+List.length(&2, U32, rest) : Nat}, N.Le(res, 60n)))))

# Active Body frame (either inside outer block, or helper right at entry [block{bt, body}])
def u.BodyFrame(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>,
  +res: Nat, +regs: Nat, +h: Nat, fr: Wa.Wasm.Frame) -> Data:
  match fr:
    case Wa.Wasm.Frame{code, labels, results, stack, locals}:
      S.P2(u.BodyKind(base, baseN, oom, res),
      S.P2({results == res : Nat},
      S.P2({List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
      S.P2(N.Le(h, List.length(&2, U32, stack)),
        S.OR(
          S.EX(d => S.P2(u.CodeOk(funcs, base, baseN, oom, regs, code, d, h), u.InLabs(funcs, base, baseN, oom, regs, d, labels))),
          Sigma<&2, &2, Wa.Wasm.Blocktype, bt => Sigma<&2, &2, List<&2, Wa.Wasm.Instr>, body =>
            S.P2({labels == Nil{} : List<&2, Wa.Wasm.Label>},
            S.P2({code == [Wa.Wasm.Instr.block{bt, body}] : List<&2, Wa.Wasm.Instr>},
            S.P2({Wa.Wasm.blocktype(ts, bt) == Some{Wa.Wasm.Type{0n, res}} : Maybe<&2, Wa.Wasm.Type>},
            S.P2(Sigma<&2, &2, List<&2, U32>, orest => {oom == Con{0, orest} : List<&2, U32>}>,
              u.CodeOk(funcs, base, baseN, oom, regs, body, 0n, 0n)))))>>)))))

# Fallible caller waiting on a callee that returns q >= 1 values (head 0 on OOM)
def u.CallersInv(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, callers: List<&2, Wa.Wasm.Frame>, +q: Nat) -> Data:
  match callers:
    case Nil{}: Empty
    case Con{Wa.Wasm.Frame{code, labels, results, _, locals}, rest}:
      S.OR(
        # 1. Cir.fn.make waiting on call 2
        S.P2({q == 1n : Nat}, S.P2({results == 1n : Nat}, S.P2({List.length(&2, U32, locals) == 6n : Nat},
          S.P2({code == [Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0},
                Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>},
          S.P2(u.FnMakeLabs(1n, labels), u.CallersInv(ts, funcs, rest, 1n)))))),
      S.OR(
        # 2. run (bottom of stack) waiting on fallible call
        Sigma<&2, &2, Nat, regs => Sigma<&2, &2, Nat, d =>
          S.P2({rest == Nil{} : List<&2, Wa.Wasm.Frame>},
          S.P2(u.BodyKind(8, 8n, Nil{}, 1n),
          S.P2({results == 1n : Nat},
          S.P2({List.length(&2, U32, locals) == 8n+regs : Nat},
          S.P2(N.Le(q, 60n),
          S.P2(u.OomCont(8, 8n, Nil{}, d, regs, q, code),
          S.P2(u.CodeOk(funcs, 8, 8n, Nil{}, regs, code, d, 0n), u.InLabs(funcs, 8, 8n, Nil{}, regs, d, labels))))))))>>,
        # 3. fallible helper waiting on fallible call
        Sigma<&2, &2, List<&2, U32>, orest => Sigma<&2, &2, Nat, regs => Sigma<&2, &2, Nat, d =>
          S.P2(u.BodyKind(0, 0n, Con{0, orest}, 1n+List.length(&2, U32, orest)),
          S.P2({results == 1n+List.length(&2, U32, orest) : Nat},
          S.P2({List.length(&2, U32, locals) == regs : Nat},
          S.P2(N.Le(q, 60n),
          S.P2(u.OomCont(0, 0n, Con{0, orest}, d, regs, q, code),
          S.P2(u.CodeOk(funcs, 0, 0n, Con{0, orest}, regs, code, d, 0n),
          S.P2(u.InLabs(funcs, 0, 0n, Con{0, orest}, regs, d, labels),
            u.CallersInv(ts, funcs, rest, 1n+List.length(&2, U32, orest)))))))))>>>))

# Fallible stack invariant (top frame is RunPre, Body, FnMake, or FnAlloc)
def u.FallibleStack(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +h: Nat, fr: Wa.Wasm.Frame, callers: List<&2, Wa.Wasm.Frame>) -> Data:
  match fr:
    case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
      +f = {Wa.Wasm.Frame{code, labels, results, stack, locals} : Wa.Wasm.Frame}
      S.OR(
        # 1. Cir.run preamble
        Sigma<&2, &2, Nat, regs =>
          S.P2({callers == Nil{} : List<&2, Wa.Wasm.Frame>},
          S.P2({labels == Nil{} : List<&2, Wa.Wasm.Label>},
          S.P2({results == 1n : Nat},
          S.P2({List.length(&2, U32, locals) == 8n+regs : Nat}, u.RunPreCode(funcs, regs, code)))))>,
      S.OR(
        # 2. run body (callers = Nil)
        Sigma<&2, &2, Nat, regs =>
          S.P2({callers == Nil{} : List<&2, Wa.Wasm.Frame>}, u.BodyFrame(ts, funcs, 8, 8n, Nil{}, 1n, regs, h, f))>,
      S.OR(
        # 3. fallible helper body
        Sigma<&2, &2, List<&2, U32>, orest => Sigma<&2, &2, Nat, regs =>
          S.P2(u.BodyFrame(ts, funcs, 0, 0n, Con{0, orest}, 1n+List.length(&2, U32, orest), regs, h, f),
            u.CallersInv(ts, funcs, callers, 1n+List.length(&2, U32, orest)))>>,
      S.OR(
        # 4. Cir.fn.make
        S.P2({results == 1n : Nat}, S.P2({List.length(&2, U32, locals) == 6n : Nat},
        S.P2(u.CallersInv(ts, funcs, callers, 1n),
          S.OR(S.P2({labels == Nil{} : List<&2, Wa.Wasm.Label>}, {code == M.body(Cr.Cir.fn.make()) : List<&2, Wa.Wasm.Instr>}),
            S.EX(d => S.P2(u.FnMakeCode(code, d), u.FnMakeLabs(d, labels))))))),
        # 5. Cir.fn.alloc
        S.P2({results == 1n : Nat}, S.P2(u.CallersInv(ts, funcs, callers, 1n),
          S.OR(S.P2({labels == Nil{} : List<&2, Wa.Wasm.Label>}, {code == M.body(Cr.Cir.fn.alloc()) : List<&2, Wa.Wasm.Instr>}),
            S.EX(d => S.P2(u.FnAllocCode(code, d), u.FnAllocLabs(d, labels))))))))))

# Full multi-frame stack invariant: 0 or more NoGrow frames on top of either Nil or a FallibleStack
def u.StackInv0(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, frames: List<&2, Wa.Wasm.Frame>) -> Data:
  match frames:
    case Nil{}: Unit
    case Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, callers}:
      S.OR(
        S.P2(u.NoGrow(funcs, code), S.P2(u.NoGrowLabs(funcs, labels), u.StackInv0(ts, funcs, callers))),
        u.FallibleStack(ts, funcs, 0n, Wa.Wasm.Frame{code, labels, results, stack, locals}, callers))

def u.FullInv(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, frames: List<&2, Wa.Wasm.Frame>) -> Data:
  match frames:
    case Nil{}: Unit
    case Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, callers}:
      S.OR(
        S.P2(u.NoGrow(funcs, code), S.P2(u.NoGrowLabs(funcs, labels), u.StackInv0(ts, funcs, callers))),
        S.EX(h => u.FallibleStack(ts, funcs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}, callers)))


# Section 4: Static code soundness (Cir.code -> u.NoGrow / u.CodeOk)
# ------------------------------------------------------------------

def u.fn_release.ok(+funcs: List<&2, Cr.Cir.Func>) -> u.NoGrow(funcs, M.body(Cr.Cir.fn.release())):
  Unit{}

def u.blk.body(xs: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match xs:
    case Con{Wa.Wasm.Instr.block{_, body}, _}: body
    case _: Nil{}

def u.fn_alloc.body() -> List<&2, Wa.Wasm.Instr>:
  u.blk.body(M.body(Cr.Cir.fn.alloc()))

def u.fn_alloc.ok() -> u.FnAllocCode(u.fn_alloc.body(), 0n):
  ({==}, (Unit{}, ({==}, (Unit{}, ({==}, (({==}, {==}), Unit{}))))))

def u.fn_make.body() -> List<&2, Wa.Wasm.Instr>:
  u.blk.body(M.body(Cr.Cir.fn.make()))

def u.fn_make.ok() -> u.FnMakeCode(u.fn_make.body(), 0n):
  ({==}, (({==}, (Unit{}, ({==}, ({==}, {==})))), Unit{}))

# Infallible code (u.NoGrow) for expressions, lists, pops, and infallible statements
def u.expr.no_grow(+funcs: List<&2, Cr.Cir.Func>, +base: U32, e: Cr.Cir.Expr, +acc: List<&2, Wa.Wasm.Instr>,
  hacc: u.NoGrow(funcs, acc)) -> u.NoGrow(funcs, Cr.Cir.code.expr(base, e, acc)):
  match e:
    case Cr.Cir.Expr.const{_}: hacc
    case Cr.Cir.Expr.get{_}: hacc
    case Cr.Cir.Expr.op{+o, a, +b}: u.expr.no_grow(funcs, base, a, Cr.Cir.code.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}), u.expr.no_grow(funcs, base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}, hacc))
    case Cr.Cir.Expr.eqz{a}: u.expr.no_grow(funcs, base, a, Con{Wa.Wasm.Instr.eqz{}, acc}, hacc)
    case Cr.Cir.Expr.field{k, c}: u.expr.no_grow(funcs, base, c, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), hacc)
    case Cr.Cir.Expr.byte{i}: u.expr.no_grow(funcs, base, i, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, hacc)
    case Cr.Cir.Expr.size{}: hacc

def u.exprs.no_grow(+funcs: List<&2, Cr.Cir.Func>, +base: U32, es: List<&2, Cr.Cir.Expr>, +acc: List<&2, Wa.Wasm.Instr>,
  hacc: u.NoGrow(funcs, acc)) -> u.NoGrow(funcs, Cr.Cir.code.exprs(base, es, acc)):
  match es:
    case Nil{}: hacc
    case Con{e, +rest}: u.expr.no_grow(funcs, base, e, Cr.Cir.code.exprs(base, rest, acc), u.exprs.no_grow(funcs, base, rest, acc, hacc))

def u.pops.no_grow(+funcs: List<&2, Cr.Cir.Func>, +base: U32, dsts: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>,
  hacc: u.NoGrow(funcs, acc)) -> u.NoGrow(funcs, Cr.Cir.code.pops(base, dsts, acc)):
  match dsts:
    case Nil{}: hacc
    case Con{r, rest}: u.pops.no_grow(funcs, base, rest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, hacc)

def u.call.infallible.go(oom_zero: Bool, foom: List<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +fn: U32,
  +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>,
  ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, foom}} : Maybe<&2, Cr.Cir.Func>},
  hno: {(Bool.not(oom_zero) || False{}) == True{} : Bool},
  hfe: {(List.is_empty(&2, U32, foom) || oom_zero) == True{} : Bool}) ->
  S.P2({oom_zero == False{} : Bool}, u.IsInfallible(funcs, U32.add(5, fn))):
  match oom_zero foom:
    case True{} _:
      Empty.absurd(S.P2({True{} == False{} : Bool}, u.IsInfallible(funcs, U32.add(5, fn))), N.false_ne_true(hno))
    case False{} Con{v0, fr}:
      Empty.absurd(S.P2({False{} == False{} : Bool}, u.IsInfallible(funcs, U32.add(5, fn))), N.false_ne_true(hfe))
    case False{} Nil{}:
      ({==}, Inr{(fn, (p, (fregs, (body, (ret, ({==}, ef))))))})

def u.call.infallible.of(mf: Maybe<&2, Cr.Cir.Func>, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat, +fn: U32,
  +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == mf : Maybe<&2, Cr.Cir.Func>},
  +ok: {V.ok.call.of(mf, True{}, False{}, regs, args, dsts, oom_zero) == True{} : Bool}) ->
  S.P2({oom_zero == False{} : Bool}, u.IsInfallible(funcs, U32.add(5, fn))):
  match mf:
    case None{}:
      Empty.absurd(S.P2({oom_zero == False{} : Bool}, u.IsInfallible(funcs, U32.add(5, fn))), N.false_ne_true(ok))
    case Some{Cr.Cir.Func{+p, +fregs, +body, +ret, +foom}}:
      +c1 = u.and.r(Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p),
        Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)) &&
        (V.ok.exprs(True{}, args, regs) && (V.ok.regs(dsts, regs) &&
        ((Bool.not(oom_zero) || False{}) && (List.is_empty(&2, U32, foom) || oom_zero)))), ok)
      +c2 = u.and.r(Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)),
        V.ok.exprs(True{}, args, regs) && (V.ok.regs(dsts, regs) &&
        ((Bool.not(oom_zero) || False{}) && (List.is_empty(&2, U32, foom) || oom_zero))), c1)
      +c3 = u.and.r(V.ok.exprs(True{}, args, regs),
        V.ok.regs(dsts, regs) && ((Bool.not(oom_zero) || False{}) && (List.is_empty(&2, U32, foom) || oom_zero)), c2)
      +c4 = u.and.r(V.ok.regs(dsts, regs), (Bool.not(oom_zero) || False{}) && (List.is_empty(&2, U32, foom) || oom_zero), c3)
      +hno = u.and.l(Bool.not(oom_zero) || False{}, List.is_empty(&2, U32, foom) || oom_zero, c4)
      +hfe = u.and.r(Bool.not(oom_zero) || False{}, List.is_empty(&2, U32, foom) || oom_zero, c4)
      u.call.infallible.go(oom_zero, foom, funcs, fn, p, fregs, body, ret, ef, hno, hfe)

def u.stmt.no_grow.call(+funcs: List<&2, Cr.Cir.Func>, +fn: U32, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>,
  +oom_zero: Bool, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, hacc: u.NoGrow(funcs, acc),
  r: S.P2({oom_zero == False{} : Bool}, u.IsInfallible(funcs, U32.add(5, fn)))) ->
  u.NoGrow(funcs, Cr.Cir.code.stmt(0, Nil{}, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, d, acc)):
  (ez, hinf) = r
  +hpop = {(%Equal.sym(Bool, oom_zero, False{}, ez) : u.NoGrow(funcs, Cr.Cir.code.pops(0, dsts, Cr.Cir.code.call_oom(0, _, dsts, Nil{}, d, acc)));
    u.pops.no_grow(funcs, 0, dsts, acc, hacc)) : u.NoGrow(funcs, Cr.Cir.code.pops(0, dsts, Cr.Cir.code.call_oom(0, oom_zero, dsts, Nil{}, d, acc)))}
  u.exprs.no_grow(funcs, 0, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(0, dsts, Cr.Cir.code.call_oom(0, oom_zero, dsts, Nil{}, d, acc))},
    (hinf, hpop))

def u.stmt.no_grow(+funcs: List<&2, Cr.Cir.Func>, s: Cr.Cir.Stmt, +regs: Nat, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +ok: {V.ok.stmt.go(True{}, False{}, funcs, s, regs, d) == True{} : Bool},
  hacc: u.NoGrow(funcs, acc)) -> u.NoGrow(funcs, Cr.Cir.code.stmt(0, Nil{}, s, d, acc)):
  match s:
    case Cr.Cir.Stmt.nop{}: hacc
    case Cr.Cir.Stmt.set{r, e}: u.expr.no_grow(funcs, 0, e, Con{Cr.Cir.i.set(Cr.Cir.l.of(0, r)), acc}, hacc)
    case Cr.Cir.Stmt.store{+k, c, +v}:
      u.expr.no_grow(funcs, 0, c, Cr.Cir.code.at(Cr.Cir.code.expr(0, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc})),
        u.expr.no_grow(funcs, 0, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc}, hacc))
    case Cr.Cir.Stmt.alloc{r}:
      Empty.absurd(u.NoGrow(funcs, Cr.Cir.code.stmt(0, Nil{}, Cr.Cir.Stmt.alloc{r}, d, acc)), N.false_ne_true(ok))
    case Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      Empty.absurd(u.NoGrow(funcs, Cr.Cir.code.stmt(0, Nil{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, d, acc)), N.false_ne_true(ok))
    case Cr.Cir.Stmt.release{c}:
      u.expr.no_grow(funcs, 0, c, Con{Wa.Wasm.Instr.call{4}, acc}, (Inl{{==}}, hacc))
    case Cr.Cir.Stmt.emit{v}:
      Empty.absurd(u.NoGrow(funcs, Cr.Cir.code.stmt(0, Nil{}, Cr.Cir.Stmt.emit{v}, d, acc)), N.false_ne_true(ok))
    case Cr.Cir.Stmt.seq{+a, +b}:
      +oka = u.and.l(V.ok.stmt.go(True{}, False{}, funcs, a, regs, d), V.ok.stmt.go(True{}, False{}, funcs, b, regs, d), ok)
      +okb = u.and.r(V.ok.stmt.go(True{}, False{}, funcs, a, regs, d), V.ok.stmt.go(True{}, False{}, funcs, b, regs, d), ok)
      u.stmt.no_grow(funcs, a, regs, d, Cr.Cir.code.stmt(0, Nil{}, b, d, acc), oka, u.stmt.no_grow(funcs, b, regs, d, acc, okb, hacc))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +okte = u.and.r(V.ok.expr.in(True{}, c, regs), V.ok.stmt.go(True{}, False{}, funcs, t, regs, 2n+d) && V.ok.stmt.go(True{}, False{}, funcs, e, regs, 1n+d), ok)
      +okt = u.and.l(V.ok.stmt.go(True{}, False{}, funcs, t, regs, 2n+d), V.ok.stmt.go(True{}, False{}, funcs, e, regs, 1n+d), okte)
      +oke = u.and.r(V.ok.stmt.go(True{}, False{}, funcs, t, regs, 2n+d), V.ok.stmt.go(True{}, False{}, funcs, e, regs, 1n+d), okte)
      ((u.expr.no_grow(funcs, 0, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.stmt(0, Nil{}, t, 2n+d, [Wa.Wasm.Instr.br{1}])}},
          u.stmt.no_grow(funcs, t, regs, 2n+d, [Wa.Wasm.Instr.br{1}], okt, Unit{})),
        u.stmt.no_grow(funcs, e, regs, 1n+d, Nil{}, oke, Unit{})), hacc)
    case Cr.Cir.Stmt.br_table{e, +n}:
      (u.expr.no_grow(funcs, 0, e, [Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}], Unit{}), hacc)
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +okib = u.and.r(Nat.is_le(rem, d), V.ok.stmt.go(True{}, False{}, funcs, inner, regs, 1n+d) && V.ok.stmt.go(True{}, False{}, funcs, body, regs, 1n+d), ok)
      +oki = u.and.l(V.ok.stmt.go(True{}, False{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(True{}, False{}, funcs, body, regs, 1n+d), okib)
      +okb = u.and.r(V.ok.stmt.go(True{}, False{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(True{}, False{}, funcs, body, regs, 1n+d), okib)
      (u.stmt.no_grow(funcs, inner, regs, 1n+d, Cr.Cir.code.stmt(0, Nil{}, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]), oki,
        u.stmt.no_grow(funcs, body, regs, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], okb, Unit{})), hacc)
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +oki = u.and.l(V.ok.stmt.go(True{}, False{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(True{}, False{}, funcs, other, regs, 1n+d), ok)
      +oko = u.and.r(V.ok.stmt.go(True{}, False{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(True{}, False{}, funcs, other, regs, 1n+d), ok)
      (u.stmt.no_grow(funcs, inner, regs, 1n+d, Cr.Cir.code.stmt(0, Nil{}, other, 1n+d, Nil{}), oki,
        u.stmt.no_grow(funcs, other, regs, 1n+d, Nil{}, oko, Unit{})), hacc)
    case Cr.Cir.Stmt.while{+c, +body}:
      +okb = u.and.r(V.ok.expr.in(True{}, c, regs), V.ok.stmt.go(True{}, False{}, funcs, body, regs, 2n+d), ok)
      ((u.expr.no_grow(funcs, 0, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(0, Nil{}, body, 2n+d, [Wa.Wasm.Instr.br{0}])}},
          u.stmt.no_grow(funcs, body, regs, 2n+d, [Wa.Wasm.Instr.br{0}], okb, Unit{})), Unit{}), hacc)
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oom_zero}:
      u.stmt.no_grow.call(funcs, fn, args, dsts, oom_zero, d, acc, hacc,
        u.call.infallible.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), funcs, regs, fn, args, dsts, oom_zero, {==}, ok))
    case Cr.Cir.Stmt.halt{s0}:
      Empty.absurd(u.NoGrow(funcs, Cr.Cir.code.stmt(0, Nil{}, Cr.Cir.Stmt.halt{s0}, d, acc)), N.false_ne_true(ok))

# Fallible code (u.CodeOk) for expressions, exprs, consts, oom, check_oom, pops, call_oom, statements
def u.expr.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  e: Cr.Cir.Expr, +acc: List<&2, Wa.Wasm.Instr>, +d: Nat, +h: Nat,
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 1n+h)) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.expr(base, e, acc), d, h):
  match e:
    case Cr.Cir.Expr.const{_}: hacc
    case Cr.Cir.Expr.get{_}: hacc
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +h1 = {(%Equal.sym(Nat, Nat.sub(1n+h, 0n), 1n+h, u.sub0(1n+h)) : u.CodeOk(funcs, base, baseN, oom, regs, acc, d, _); hacc) :
        u.CodeOk(funcs, base, baseN, oom, regs, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}, d, 2n+h)}
      u.expr.code_ok(funcs, base, baseN, oom, regs, a, Cr.Cir.code.expr(base, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}), d, h,
        u.expr.code_ok(funcs, base, baseN, oom, regs, b, Con{Cr.Cir.i.op(Cr.Cir.op.wasm(o)), acc}, d, 1n+h, h1))
    case Cr.Cir.Expr.eqz{a}:
      u.expr.code_ok(funcs, base, baseN, oom, regs, a, Con{Wa.Wasm.Instr.eqz{}, acc}, d, h, hacc)
    case Cr.Cir.Expr.field{+k, +c}:
      +h1 = {(%Equal.sym(Nat, Nat.sub(1n+h, 0n), 1n+h, u.sub0(1n+h)) : u.CodeOk(funcs, base, baseN, oom, regs, Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}, d, _); hacc) :
        u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), d, 1n+h)}
      u.expr.code_ok(funcs, base, baseN, oom, regs, c, Cr.Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}), d, h, h1)
    case Cr.Cir.Expr.byte{+i}:
      +h1 = {(%Equal.sym(Nat, Nat.sub(1n+h, 0n), 1n+h, u.sub0(1n+h)) : u.CodeOk(funcs, base, baseN, oom, regs, Con{Wa.Wasm.Instr.load8_u{0}, acc}, d, _); hacc) :
        u.CodeOk(funcs, base, baseN, oom, regs, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, d, 1n+h)}
      u.expr.code_ok(funcs, base, baseN, oom, regs, i, Con{Cr.Cir.i.get(0), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}}, d, h, h1)
    case Cr.Cir.Expr.size{}: hacc

def u.exprs.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  es: List<&2, Cr.Cir.Expr>, +acc: List<&2, Wa.Wasm.Instr>, +d: Nat, +h: Nat,
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, Nat.add(List.length(&2, Cr.Cir.Expr, es), h))) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.exprs(base, es, acc), d, h):
  match es:
    case Nil{}: hacc
    case Con{+e, +rest}:
      +h1 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Cr.Cir.Expr, rest), 1n+h), 1n+Nat.add(List.length(&2, Cr.Cir.Expr, rest), h), N.add_succ_r(List.length(&2, Cr.Cir.Expr, rest), h)) :
        u.CodeOk(funcs, base, baseN, oom, regs, acc, d, _); hacc) :
        u.CodeOk(funcs, base, baseN, oom, regs, acc, d, Nat.add(List.length(&2, Cr.Cir.Expr, rest), 1n+h))}
      u.expr.code_ok(funcs, base, baseN, oom, regs, e, Cr.Cir.code.exprs(base, rest, acc), d, h,
        u.exprs.code_ok(funcs, base, baseN, oom, regs, rest, acc, d, 1n+h, h1))

def u.consts.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  xs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>, +d: Nat, +h: Nat,
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, Nat.add(List.length(&2, U32, xs), h))) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.consts(xs, acc), d, h):
  match xs:
    case Nil{}: hacc
    case Con{_, +rest}:
      +h1 = {(%Equal.sym(Nat, Nat.add(List.length(&2, U32, rest), 1n+h), 1n+Nat.add(List.length(&2, U32, rest), h), N.add_succ_r(List.length(&2, U32, rest), h)) :
        u.CodeOk(funcs, base, baseN, oom, regs, acc, d, _); hacc) :
        u.CodeOk(funcs, base, baseN, oom, regs, acc, d, Nat.add(List.length(&2, U32, rest), 1n+h))}
      u.consts.code_ok(funcs, base, baseN, oom, regs, rest, acc, d, 1n+h, h1)

def u.oom.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom0: List<&2, U32>, +regs: Nat,
  oom: List<&2, U32>, +d: Nat, +h: Nat) ->
  u.CodeOk(funcs, base, baseN, oom0, regs, [Cr.Cir.code.oom(oom, d)], d, h):
  match oom:
    case Nil{}: ({==}, (Unit{}, Unit{}))
    case Con{_, +rest}: ({==}, (u.consts.code_ok(funcs, base, baseN, oom0, regs, rest, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}], 1n+d, 1n, Unit{}), Unit{}))

def u.check_oom.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  +r: U32, +d: Nat, +h: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.check_oom(r, oom, d, acc), d, h):
  ({==}, (u.oom.code_ok(funcs, base, baseN, oom, regs, oom, 1n+d, 0n), hacc))

def u.sub.succ(h: Nat, n: Nat) -> {Nat.sub(h, 1n+n) == Nat.sub(Nat.sub(h, n), 1n) : Nat}:
  match h n:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+p 0n: {==}
    case 1n+p 1n+q: u.sub.succ(p, q)

def u.pops.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  dsts: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>, +d: Nat, +h: Nat,
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, Nat.sub(h, List.length(&2, Nat, dsts)))) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.pops(base, dsts, acc), d, h):
  match dsts:
    case Nil{}:
      %u.sub0(h) : u.CodeOk(funcs, base, baseN, oom, regs, acc, d, _)
      hacc
    case Con{+r, +rest}:
      +h1 = u.pops.code_ok(funcs, base, baseN, oom, regs, rest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, d, h,
        (%u.sub.succ(h, List.length(&2, Nat, rest)) : u.CodeOk(funcs, base, baseN, oom, regs, acc, d, _); hacc))
      h1

def u.call_oom.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  oom_zero: Bool, dsts: List<&2, Nat>, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc), d, 0n):
  match oom_zero dsts:
    case True{} Con{r, _}: u.check_oom.code_ok(funcs, base, baseN, oom, regs, Cr.Cir.l.of(base, r), d, 0n, acc, hacc)
    case True{} Nil{}: hacc
    case False{} _: hacc

def u.halt.res.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  ok: Bool, +d: Nat) ->
  u.CodeOk(funcs, base, baseN, oom, regs, List.append(&2, Wa.Wasm.Instr, Cr.Cir.code.result(ok), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]), 1n+d, 0n):
  match ok:
    case True{}: Unit{}
    case False{}: Unit{}

def u.lof.nat.b8(+base: U32, +baseN: Nat, +r: Nat, +regs: Nat, +M: U32,
  e8: {base == 8 : U32}, +e8n: {baseN == 8n : Nat},
  hr: N.Le(1n+r, regs), hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M))) ->
  {U32.to_nat(Cr.Cir.l.of(base, r)) == Nat.add(baseN, r) : Nat}:
  %Equal.sym(U32, base, 8, e8) : {U32.to_nat(Cr.Cir.l.of(_, r)) == Nat.add(baseN, r) : Nat}
  %Equal.sym(Nat, baseN, 8n, e8n) : {U32.to_nat(Cr.Cir.l.of(8, r)) == Nat.add(_, r) : Nat}
  +h8 = {(%e8n : N.Le(Nat.add(_, regs), U32.to_nat(M)); hM) : N.Le(8n+regs, U32.to_nat(M))}
  Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(8, r)), U32.to_nat(U32.from_nat(8n+r)), 8n+r,
    Equal.cong(U32, Nat, z => U32.to_nat(z), Cr.Cir.l.of(8, r), U32.from_nat(8n+r), V.add8(r)),
    M.tofrom(8n+r, M, N.le_trans(8n+r, 8n+regs, U32.to_nat(M), N.weaken(r, regs, hr), h8)))

def u.lof.nat.b0(+base: U32, +baseN: Nat, +r: Nat, +regs: Nat, +M: U32,
  e0: {base == 0 : U32}, +e0n: {baseN == 0n : Nat},
  hr: N.Le(1n+r, regs), hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M))) ->
  {U32.to_nat(Cr.Cir.l.of(base, r)) == Nat.add(baseN, r) : Nat}:
  %Equal.sym(U32, base, 0, e0) : {U32.to_nat(Cr.Cir.l.of(_, r)) == Nat.add(baseN, r) : Nat}
  %Equal.sym(Nat, baseN, 0n, e0n) : {U32.to_nat(Cr.Cir.l.of(0, r)) == Nat.add(_, r) : Nat}
  +h0 = {(%e0n : N.Le(Nat.add(_, regs), U32.to_nat(M)); hM) : N.Le(regs, U32.to_nat(M))}
  Equal.trans(Nat, U32.to_nat(Cr.Cir.l.of(0, r)), U32.to_nat(U32.from_nat(r)), r,
    Equal.cong(U32, Nat, z => U32.to_nat(z), Cr.Cir.l.of(0, r), U32.from_nat(r), V.add0(r)),
    M.tofrom(r, M, N.le_trans(r, regs, U32.to_nat(M), N.weaken(r, regs, hr), h0)))

def u.lof.nat(+base: U32, +baseN: Nat, +r: Nat, +regs: Nat, +M: U32,
  eb: S.OR(S.P2({base == 8 : U32}, {baseN == 8n : Nat}), S.P2({base == 0 : U32}, {baseN == 0n : Nat})),
  hr: N.Le(1n+r, regs), hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M))) ->
  {U32.to_nat(Cr.Cir.l.of(base, r)) == Nat.add(baseN, r) : Nat}:
  match eb:
    case Inl{p}:
      (e8, e8n) = p
      u.lof.nat.b8(base, baseN, r, regs, M, e8, e8n, hr, hM)
    case Inr{p}:
      (e0, e0n) = p
      u.lof.nat.b0(base, baseN, r, regs, M, e0, e0n, hr, hM)

# Depth bound helpers for u.stmt.code_ok
def u.ns.le_add_l(+d: Nat, +a: Nat, +b: Nat, +MD: U32, h: N.Le(4n+Nat.add(d, Nat.add(a, b)), U32.to_nat(MD))) ->
  N.Le(4n+Nat.add(d, a), U32.to_nat(MD)):
  N.le_trans(4n+Nat.add(d, a), 4n+Nat.add(d, Nat.add(a, b)), U32.to_nat(MD),
    N.add_mono(d, d, a, Nat.add(a, b), N.le_refl(d), N.le_add_r(a, b)), h)

def u.ns.le_add_r(+d: Nat, +a: Nat, +b: Nat, +MD: U32, h: N.Le(4n+Nat.add(d, Nat.add(a, b)), U32.to_nat(MD))) ->
  N.Le(4n+Nat.add(d, b), U32.to_nat(MD)):
  N.le_trans(4n+Nat.add(d, b), 4n+Nat.add(d, Nat.add(a, b)), U32.to_nat(MD),
    N.add_mono(d, d, b, Nat.add(a, b), N.le_refl(d), N.le_add_l(a, b)), h)

def u.ns.le_shift(+d: Nat, +k: Nat, +x: Nat, +y: Nat, +MD: U32,
  hk: N.Le(Nat.add(k, x), y), h: N.Le(4n+Nat.add(d, y), U32.to_nat(MD))) ->
  N.Le(4n+Nat.add(Nat.add(k, d), x), U32.to_nat(MD)):
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(k, d), x), Nat.add(k, Nat.add(d, x)), Nat.add(d, Nat.add(k, x)),
    Z.add.assoc(k, d, x), Equal.sym(Nat, Nat.add(d, Nat.add(k, x)), Nat.add(k, Nat.add(d, x)), CS.shk(d, k, x)))
  N.le_rw_l(4n+Nat.add(d, Nat.add(k, x)), 4n+Nat.add(Nat.add(k, d), x), U32.to_nat(MD),
    Equal.cong(Nat, Nat, z => 4n+z, Nat.add(d, Nat.add(k, x)), Nat.add(Nat.add(k, d), x), Equal.sym(Nat, Nat.add(Nat.add(k, d), x), Nat.add(d, Nat.add(k, x)), e1)),
    N.le_trans(4n+Nat.add(d, Nat.add(k, x)), 4n+Nat.add(d, y), U32.to_nat(MD), N.add_mono(d, d, Nat.add(k, x), y, N.le_refl(d), hk), h))

def u.ns.tofrom2(+d: Nat, +ns: Nat, +MD: U32, h: N.Le(4n+Nat.add(d, ns), U32.to_nat(MD))) ->
  {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat}:
  M.tofrom(2n+d, MD, N.le_trans(2n+d, 4n+Nat.add(d, ns), U32.to_nat(MD),
    N.le_trans(2n+d, 4n+d, 4n+Nat.add(d, ns), N.le_succ(2n+d, 3n+d, N.le_succ(2n+d, 2n+d, N.le_refl(2n+d))), N.le_add_r(d, ns)), h))

def u.ns.tofrom3(+d: Nat, +ns: Nat, +MD: U32, h: N.Le(4n+Nat.add(d, ns), U32.to_nat(MD))) ->
  {U32.to_nat(U32.from_nat(3n+d)) == 3n+d : Nat}:
  M.tofrom(3n+d, MD, N.le_trans(3n+d, 4n+Nat.add(d, ns), U32.to_nat(MD),
    N.le_trans(3n+d, 4n+d, 4n+Nat.add(d, ns), N.le_succ(3n+d, 3n+d, N.le_refl(3n+d)), N.le_add_r(d, ns)), h))

def u.zero.ne.succ(n: Nat, e: {0n == 1n+n : Nat}) -> Empty:
  +eb = Equal.cong(Nat, Bool, z => Nat.is_zero(z), 0n, 1n+n, e)
  N.true_ne_false(eb)

def u.call.fallible.dsts(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, +M: U32, +MD: U32,
  +fn: U32, +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +orest: List<&2, U32>,
  +args: List<&2, Cr.Cir.Expr>, dsts: List<&2, Nat>, +oom_zero: Bool,
  +eb: S.OR(S.P2({base == 8 : U32}, {baseN == 8n : Nat}), S.P2({base == 0 : U32}, {baseN == 0n : Nat})),
  +hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M)),
  +htf: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, Con{0, orest}}} : Maybe<&2, Cr.Cir.Func>},
  +heqa: {List.length(&2, Cr.Cir.Expr, args) == p : Nat},
  +heqd: {List.length(&2, Nat, dsts) == 1n+List.length(&2, U32, orest) : Nat},
  +heqr: {List.length(&2, Cr.Cir.Expr, ret) == 1n+List.length(&2, U32, orest) : Nat},
  +h60: N.Le(1n+List.length(&2, U32, orest), 60n),
  +hregs: {V.ok.regs(dsts, regs) == True{} : Bool},
  +hoz: {oom_zero == True{} : Bool},
  +hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs,
    Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))},
    d, List.length(&2, Cr.Cir.Expr, args)):
  match dsts:
    case Nil{}:
      Empty.absurd(u.CodeOk(funcs, base, baseN, oom, regs,
        Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, Nil{}, Cr.Cir.code.call_oom(base, oom_zero, Nil{}, oom, d, acc))},
        d, List.length(&2, Cr.Cir.Expr, args)), u.zero.ne.succ(List.length(&2, U32, orest), heqd))
    case Con{+r0, +rrest}:
      %Equal.sym(Bool, oom_zero, True{}, hoz) :
        u.CodeOk(funcs, base, baseN, oom, regs,
          Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, Con{r0, rrest}, Cr.Cir.code.call_oom(base, _, Con{r0, rrest}, oom, d, acc))},
          d, List.length(&2, Cr.Cir.Expr, args))
      +q = 1n+List.length(&2, U32, orest)
      +hr0 = u.lt.le(r0, regs, u.and.l(Nat.is_lt(r0, regs), V.ok.regs(rrest, regs), hregs))
      +hlof = u.lof.nat(base, baseN, r0, regs, M, eb, hr0, hM)
      +hph = N.le_rw_r(p, p, List.length(&2, Cr.Cir.Expr, args), Equal.sym(Nat, List.length(&2, Cr.Cir.Expr, args), p, heqa), N.le_refl(p))
      +hchk = u.check_oom.code_ok(funcs, base, baseN, oom, regs, Cr.Cir.l.of(base, r0), d, 0n, acc, hacc)
      +hpop = u.pops.code_ok(funcs, base, baseN, oom, regs, Con{r0, rrest}, Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r0), oom, d, acc), d, 0n, hchk)
      Inr{(q, (Inr{Inr{(fn, (p, (fregs, (body, (ret, (orest, ({==}, (ef, ({==}, (heqr, (hph, h60)))))))))))}} ,
        ((r0, (rrest, (acc, (hr0, (hlof, (heqd, (htf, {==}))))))), hpop)))}

def u.zero.sub(n: Nat) -> {Nat.sub(0n, n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def u.call.code_ok.go(foom: List<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, +M: U32, +MD: U32,
  +fn: U32, +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>,
  +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +eb: S.OR(S.P2({base == 8 : U32}, {baseN == 8n : Nat}), S.P2({base == 0 : U32}, {baseN == 0n : Nat})),
  +hokf: {V.ok.funcs(funcs, funcs) == True{} : Bool}, +hooms: CS.OomsOk(funcs),
  +hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M)), +htf: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  +ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, foom}} : Maybe<&2, Cr.Cir.Func>},
  +heqa: {List.length(&2, Cr.Cir.Expr, args) == p : Nat},
  +heqdr: {List.length(&2, Nat, dsts) == List.length(&2, Cr.Cir.Expr, ret) : Nat},
  +hregs: {V.ok.regs(dsts, regs) == True{} : Bool},
  +hfe: {(List.is_empty(&2, U32, foom) || oom_zero) == True{} : Bool},
  +hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs,
    Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))},
    d, List.length(&2, Cr.Cir.Expr, args)):
  match foom:
    case Nil{}:
      +hpop = u.pops.code_ok(funcs, base, baseN, oom, regs, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc), d, 0n,
        (%Equal.sym(Nat, Nat.sub(0n, List.length(&2, Nat, dsts)), 0n, u.zero.sub(List.length(&2, Nat, dsts))) :
          u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc), d, _);
         u.call_oom.code_ok(funcs, base, baseN, oom, regs, oom_zero, dsts, d, acc, hacc)))
      Inl{(Inr{(fn, (p, (fregs, (body, (ret, ({==}, ef))))))}, hpop)}
    case Con{+v0, +orest}:
      +hok1 = u.get.ok.func(funcs, funcs, U32.to_nat(fn), Cr.Cir.Func{p, fregs, body, ret, Con{v0, orest}}, hokf, ef)
      +hpr = u.and.r(Nat.is_le(p, fregs),
        V.ok.oom(Con{v0, orest}, List.length(&2, Cr.Cir.Expr, ret)) &&
        (V.ok.exprs(True{}, ret, fregs) && V.ok.stmt.go(True{}, True{}, funcs, body, fregs, 0n)), hok1)
      +hoom = u.and.l(V.ok.oom(Con{v0, orest}, List.length(&2, Cr.Cir.Expr, ret)),
        V.ok.exprs(True{}, ret, fregs) && V.ok.stmt.go(True{}, True{}, funcs, body, fregs, 0n), hpr)
      +ev0 = Y.U32.eq(v0, 0, u.and.l(U32.is_zero(v0), Nat.is_eq(1n+List.length(&2, U32, orest), List.length(&2, Cr.Cir.Expr, ret)), hoom))
      +heqro = Equal.sym(Nat, 1n+List.length(&2, U32, orest), List.length(&2, Cr.Cir.Expr, ret),
        u.nat.eq(1n+List.length(&2, U32, orest), List.length(&2, Cr.Cir.Expr, ret),
          u.and.r(U32.is_zero(v0), Nat.is_eq(1n+List.length(&2, U32, orest), List.length(&2, Cr.Cir.Expr, ret)), hoom)))
      +ef0 = {(%ev0 : {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, Con{_, orest}}} : Maybe<&2, Cr.Cir.Func>}; ef) :
        {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, Con{0, orest}}} : Maybe<&2, Cr.Cir.Func>}}
      +h60 = u.get.oom.le(funcs, U32.to_nat(fn), p, fregs, body, ret, Con{0, orest}, hooms, ef0)
      u.call.fallible.dsts(funcs, base, baseN, oom, regs, d, acc, M, MD, fn, p, fregs, body, ret, orest, args, dsts, oom_zero,
        eb, hM, htf, ef0, heqa, Equal.trans(Nat, List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret), 1n+List.length(&2, U32, orest), heqdr, heqro),
        heqro, h60, hregs, hfe, hacc)

def u.call.code_ok.of(mf: Maybe<&2, Cr.Cir.Func>, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, +M: U32, +MD: U32,
  +fn: U32, +args: List<&2, Cr.Cir.Expr>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +eb: S.OR(S.P2({base == 8 : U32}, {baseN == 8n : Nat}), S.P2({base == 0 : U32}, {baseN == 0n : Nat})),
  +hokf: {V.ok.funcs(funcs, funcs) == True{} : Bool}, +hooms: CS.OomsOk(funcs),
  +hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M)), +htf: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == mf : Maybe<&2, Cr.Cir.Func>},
  +ok: {V.ok.call.of(mf, in_func, True{}, regs, args, dsts, oom_zero) == True{} : Bool},
  +hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs,
    Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))},
    d, List.length(&2, Cr.Cir.Expr, args)):
  match mf:
    case None{}:
      Empty.absurd(u.CodeOk(funcs, base, baseN, oom, regs,
        Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))},
        d, List.length(&2, Cr.Cir.Expr, args)), N.false_ne_true(ok))
    case Some{Cr.Cir.Func{+p, +fregs, +body, +ret, +foom}}:
      +heqa = u.nat.eq(List.length(&2, Cr.Cir.Expr, args), p,
        u.and.l(Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p),
          Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)) &&
          (V.ok.exprs(in_func, args, regs) && (V.ok.regs(dsts, regs) &&
          ((Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero)))), ok))
      +c1 = u.and.r(Nat.is_eq(List.length(&2, Cr.Cir.Expr, args), p),
        Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)) &&
        (V.ok.exprs(in_func, args, regs) && (V.ok.regs(dsts, regs) &&
        ((Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero)))), ok)
      +heqdr = u.nat.eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret),
        u.and.l(Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)),
          V.ok.exprs(in_func, args, regs) && (V.ok.regs(dsts, regs) &&
          ((Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero))), c1))
      +c2 = u.and.r(Nat.is_eq(List.length(&2, Nat, dsts), List.length(&2, Cr.Cir.Expr, ret)),
        V.ok.exprs(in_func, args, regs) && (V.ok.regs(dsts, regs) &&
        ((Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero))), c1)
      +c3 = u.and.r(V.ok.exprs(in_func, args, regs),
        V.ok.regs(dsts, regs) && ((Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero)), c2)
      +hregs = u.and.l(V.ok.regs(dsts, regs), (Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero), c3)
      +c4 = u.and.r(V.ok.regs(dsts, regs), (Bool.not(oom_zero) || True{}) && (List.is_empty(&2, U32, foom) || oom_zero), c3)
      +hfe = u.and.r(Bool.not(oom_zero) || True{}, List.is_empty(&2, U32, foom) || oom_zero, c4)
      u.call.code_ok.go(foom, funcs, in_func, base, baseN, oom, regs, d, acc, M, MD, fn, p, fregs, body, ret, args, dsts, oom_zero,
        eb, hokf, hooms, hM, htf, ef, heqa, heqdr, hregs, hfe, hacc)

def u.emit.code_ok(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  +v: Cr.Cir.Expr, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  e8: {base == 8 : U32}, eoom: {oom == Nil{} : List<&2, U32>},
  htf3: {U32.to_nat(U32.from_nat(3n+d)) == 3n+d : Nat},
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.emit(base, v, d, acc), d, 0n):
  +ha1 = u.expr.code_ok(funcs, base, baseN, oom, regs, v,
    Con{Wa.Wasm.Instr.store8{0}, Con{Cr.Cir.i.get(Cr.Cir.l.outn()), Con{Cr.Cir.i.const(1), Con{Cr.Cir.i.op(Wa.Wasm.Op.add{}), Con{Cr.Cir.i.set(Cr.Cir.l.outn()), acc}}}}},
    d, 1n, hacc)
  ({==}, (({==}, (Unit{}, Unit{})), ({==}, (({==}, ((e8, (eoom, (0, (U32.from_nat(3n+d), (htf3, {==}))))), Unit{})), ha1))))

def u.eb.strip(+in_func: Bool, +base: U32, +baseN: Nat, +oom: List<&2, U32>,
  eb: S.OR(S.P2({in_func == False{} : Bool}, S.P2({base == 8 : U32}, S.P2({baseN == 8n : Nat}, {oom == Nil{} : List<&2, U32>}))),
           S.P2({in_func == True{} : Bool}, S.P2({base == 0 : U32}, {baseN == 0n : Nat})))) ->
  S.OR(S.P2({base == 8 : U32}, {baseN == 8n : Nat}), S.P2({base == 0 : U32}, {baseN == 0n : Nat})):
  match eb:
    case Inl{p}:
      (_, p1) = p
      (e8, p2) = p1
      (e8n, _) = p2
      Inl{(e8, e8n)}
    case Inr{p}:
      (_, p1) = p
      (e0, e0n) = p1
      Inr{(e0, e0n)}

def u.stmt.code_ok.emit(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  +v: Cr.Cir.Expr, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, +MD: U32,
  eb: S.OR(S.P2({in_func == False{} : Bool}, S.P2({base == 8 : U32}, S.P2({baseN == 8n : Nat}, {oom == Nil{} : List<&2, U32>}))),
           S.P2({in_func == True{} : Bool}, S.P2({base == 0 : U32}, {baseN == 0n : Nat}))),
  hd: N.Le(4n+Nat.add(d, CS.NS(Cr.Cir.Stmt.emit{v})), U32.to_nat(MD)),
  ok: {V.ok.stmt.go(in_func, True{}, funcs, Cr.Cir.Stmt.emit{v}, regs, d) == True{} : Bool},
  hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.emit(base, v, d, acc), d, 0n):
  match eb:
    case Inr{p}:
      (et, _) = p
      +hnt = u.and.l(Bool.not(in_func), V.ok.expr.in(in_func, v, regs), ok)
      Empty.absurd(u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.emit(base, v, d, acc), d, 0n),
        N.false_ne_true({(%et : {Bool.not(_) == True{} : Bool}; hnt) : {False{} == True{} : Bool}}))
    case Inl{p}:
      (_, p1) = p
      (e8, p2) = p1
      (_, eoom) = p2
      u.emit.code_ok(funcs, base, baseN, oom, regs, v, d, acc, e8, eoom, u.ns.tofrom3(d, CS.NS(Cr.Cir.Stmt.emit{v}), MD, hd), hacc)

def u.stmt.code_ok(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  s: Cr.Cir.Stmt, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>, +M: U32, +MD: U32,
  +eb: S.OR(S.P2({in_func == False{} : Bool}, S.P2({base == 8 : U32}, S.P2({baseN == 8n : Nat}, {oom == Nil{} : List<&2, U32>}))),
            S.P2({in_func == True{} : Bool}, S.P2({base == 0 : U32}, {baseN == 0n : Nat}))),
  +hokf: {V.ok.funcs(funcs, funcs) == True{} : Bool}, +hooms: CS.OomsOk(funcs),
  +hM: N.Le(Nat.add(baseN, regs), U32.to_nat(M)),
  +hd: N.Le(4n+Nat.add(d, CS.NS(s)), U32.to_nat(MD)),
  +ok: {V.ok.stmt.go(in_func, True{}, funcs, s, regs, d) == True{} : Bool},
  +hacc: u.CodeOk(funcs, base, baseN, oom, regs, acc, d, 0n)) ->
  u.CodeOk(funcs, base, baseN, oom, regs, Cr.Cir.code.stmt(base, oom, s, d, acc), d, 0n):
  match s:
    case Cr.Cir.Stmt.nop{}: hacc
    case Cr.Cir.Stmt.set{r, e}:
      u.expr.code_ok(funcs, base, baseN, oom, regs, e, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, d, 0n, hacc)
    case Cr.Cir.Stmt.store{+k, +c, +v}:
      u.expr.code_ok(funcs, base, baseN, oom, regs, c,
        Cr.Cir.code.at(Cr.Cir.code.expr(base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc})), d, 0n,
        u.expr.code_ok(funcs, base, baseN, oom, regs, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc}, d, 1n, hacc))
    case Cr.Cir.Stmt.alloc{+r}:
      +hr = u.lt.le(r, regs, ok)
      +hlof = u.lof.nat(base, baseN, r, regs, M, u.eb.strip(in_func, base, baseN, oom, eb), hr, hM)
      +htf = u.ns.tofrom2(d, 1n, MD, hd)
      +hchk = u.check_oom.code_ok(funcs, base, baseN, oom, regs, Cr.Cir.l.of(base, r), d, 0n, acc, hacc)
      Inr{(1n, (Inl{({==}, {==})}, ((r, (Nil{}, (acc, (hr, (hlof, ({==}, (htf, {==}))))))), hchk)))}
    case Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +hr = u.lt.le(r, regs, u.and.l(Nat.is_lt(r, regs), V.ok.expr.in(in_func, f0, regs) && (V.ok.expr.in(in_func, f1, regs) && (V.ok.expr.in(in_func, f2, regs) && V.ok.expr.in(in_func, f3, regs))), ok))
      +hlof = u.lof.nat(base, baseN, r, regs, M, u.eb.strip(in_func, base, baseN, oom, eb), hr, hM)
      +htf = u.ns.tofrom2(d, CS.NS(Cr.Cir.Stmt.make{r, f0, f1, f2, f3}), MD, hd)
      +hchk = u.check_oom.code_ok(funcs, base, baseN, oom, regs, Cr.Cir.l.of(base, r), d, 0n, acc, hacc)
      +hcall = {Inr{(1n, (Inr{Inl{({==}, ({==}, Unit{}))}}, ((r, (Nil{}, (acc, (hr, (hlof, ({==}, (htf, {==}))))))), hchk)))} :
        u.CodeOk(funcs, base, baseN, oom, regs, Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}}, d, 4n)}
      u.expr.code_ok(funcs, base, baseN, oom, regs, f0, Cr.Cir.code.expr(base, f1, Cr.Cir.code.expr(base, f2, Cr.Cir.code.expr(base, f3, Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}}))), d, 0n,
        u.expr.code_ok(funcs, base, baseN, oom, regs, f1, Cr.Cir.code.expr(base, f2, Cr.Cir.code.expr(base, f3, Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}})), d, 1n,
          u.expr.code_ok(funcs, base, baseN, oom, regs, f2, Cr.Cir.code.expr(base, f3, Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}}), d, 2n,
            u.expr.code_ok(funcs, base, baseN, oom, regs, f3, Con{Wa.Wasm.Instr.call{3}, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), Cr.Cir.code.check_oom(Cr.Cir.l.of(base, r), oom, d, acc)}}, d, 3n, hcall))))
    case Cr.Cir.Stmt.release{+c}:
      u.expr.code_ok(funcs, base, baseN, oom, regs, c, Con{Wa.Wasm.Instr.call{4}, acc}, d, 0n, Inl{(Inl{{==}}, hacc)})
    case Cr.Cir.Stmt.emit{+v}:
      u.stmt.code_ok.emit(funcs, in_func, base, baseN, oom, regs, v, d, acc, MD, eb, hd, ok, hacc)
    case Cr.Cir.Stmt.seq{+a, +b}:
      +oka = u.and.l(V.ok.stmt.go(in_func, True{}, funcs, a, regs, d), V.ok.stmt.go(in_func, True{}, funcs, b, regs, d), ok)
      +okb = u.and.r(V.ok.stmt.go(in_func, True{}, funcs, a, regs, d), V.ok.stmt.go(in_func, True{}, funcs, b, regs, d), ok)
      u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, a, d, Cr.Cir.code.stmt(base, oom, b, d, acc), M, MD, eb, hokf, hooms, hM,
        u.ns.le_add_l(d, CS.NS(a), CS.NS(b), MD, hd), oka,
        u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, b, d, acc, M, MD, eb, hokf, hooms, hM,
          u.ns.le_add_r(d, CS.NS(a), CS.NS(b), MD, hd), okb, hacc))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      +okte = u.and.r(V.ok.expr.in(in_func, c, regs), V.ok.stmt.go(in_func, True{}, funcs, t, regs, 2n+d) && V.ok.stmt.go(in_func, True{}, funcs, e, regs, 1n+d), ok)
      +okt = u.and.l(V.ok.stmt.go(in_func, True{}, funcs, t, regs, 2n+d), V.ok.stmt.go(in_func, True{}, funcs, e, regs, 1n+d), okte)
      +oke = u.and.r(V.ok.stmt.go(in_func, True{}, funcs, t, regs, 2n+d), V.ok.stmt.go(in_func, True{}, funcs, e, regs, 1n+d), okte)
      +nsif = CS.NS(Cr.Cir.Stmt.if{c, t, e})
      +h2t = N.le_trans(2n+CS.NS(t), Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), nsif,
        N.le_trans(2n+CS.NS(t), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)),
          N.le_rw_r(2n+CS.NS(t), 1n+Nat.add(CS.NE(c), 1n+CS.NS(t)), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), Z.add.comm(1n, Nat.add(CS.NE(c), 1n+CS.NS(t))),
            N.le_add_l(CS.NE(c), 1n+CS.NS(t))),
          N.le_add_r(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e))),
        N.le_add_r(Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), 1n))
      +h1e = N.le_rw_r(1n+CS.NS(e), Nat.add(CS.NS(e), 1n), nsif, Z.add.comm(1n, CS.NS(e)),
        N.le_trans(Nat.add(CS.NS(e), 1n), Nat.add(Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), 1n), nsif,
          Z.le.add_r(CS.NS(e), Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), 1n, N.le_add_l(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e))),
          N.le_refl(nsif)))
      +ht = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, t, 2n+d, [Wa.Wasm.Instr.br{1}], M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 2n, CS.NS(t), nsif, MD, h2t, hd), okt, Unit{})
      +he = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, e, 1n+d, Nil{}, M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(e), nsif, MD, h1e, hd), oke, Unit{})
      ({==}, (({==}, (u.expr.code_ok(funcs, base, baseN, oom, regs, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])}}, 2n+d, 0n, ht), he)), hacc))
    case Cr.Cir.Stmt.br_table{e, +n}:
      ({==}, (u.expr.code_ok(funcs, base, baseN, oom, regs, e, [Wa.Wasm.Instr.br_table{Cr.Cir.code.iota(n, 0), U32.from_nat(n)}], 1n+d, 0n, Unit{}), hacc))
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +okib = u.and.r(Nat.is_le(rem, d), V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d) && V.ok.stmt.go(in_func, True{}, funcs, body, regs, 1n+d), ok)
      +oki = u.and.l(V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(in_func, True{}, funcs, body, regs, 1n+d), okib)
      +okb = u.and.r(V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(in_func, True{}, funcs, body, regs, 1n+d), okib)
      +nsa = CS.NS(Cr.Cir.Stmt.arm{inner, body, rem})
      +h1i = N.le_rw_r(1n+CS.NS(inner), Nat.add(CS.NS(inner), 1n), nsa, Z.add.comm(1n, CS.NS(inner)),
        Z.le.add_r(CS.NS(inner), Nat.add(CS.NS(inner), CS.NS(body)), 1n, N.le_add_r(CS.NS(inner), CS.NS(body))))
      +h1b = N.le_rw_r(1n+CS.NS(body), Nat.add(CS.NS(body), 1n), nsa, Z.add.comm(1n, CS.NS(body)),
        Z.le.add_r(CS.NS(body), Nat.add(CS.NS(inner), CS.NS(body)), 1n, N.le_add_l(CS.NS(inner), CS.NS(body))))
      +hb = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(body), nsa, MD, h1b, hd), okb, Unit{})
      +hi = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, inner, 1n+d, Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]), M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(inner), nsa, MD, h1i, hd), oki, hb)
      ({==}, (hi, hacc))
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +oki = u.and.l(V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(in_func, True{}, funcs, other, regs, 1n+d), ok)
      +oko = u.and.r(V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(in_func, True{}, funcs, other, regs, 1n+d), ok)
      +nss = CS.NS(Cr.Cir.Stmt.switch_end{inner, other})
      +h1i = N.le_rw_r(1n+CS.NS(inner), Nat.add(CS.NS(inner), 1n), nss, Z.add.comm(1n, CS.NS(inner)),
        Z.le.add_r(CS.NS(inner), Nat.add(CS.NS(inner), CS.NS(other)), 1n, N.le_add_r(CS.NS(inner), CS.NS(other))))
      +h1o = N.le_rw_r(1n+CS.NS(other), Nat.add(CS.NS(other), 1n), nss, Z.add.comm(1n, CS.NS(other)),
        Z.le.add_r(CS.NS(other), Nat.add(CS.NS(inner), CS.NS(other)), 1n, N.le_add_l(CS.NS(inner), CS.NS(other))))
      +ho = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, other, 1n+d, Nil{}, M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(other), nss, MD, h1o, hd), oko, Unit{})
      +hi = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, inner, 1n+d, Cr.Cir.code.stmt(base, oom, other, 1n+d, Nil{}), M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(inner), nss, MD, h1i, hd), oki, ho)
      ({==}, (hi, hacc))
    case Cr.Cir.Stmt.while{+c, +body}:
      +okb = u.and.r(V.ok.expr.in(in_func, c, regs), V.ok.stmt.go(in_func, True{}, funcs, body, regs, 2n+d), ok)
      +nsw = CS.NS(Cr.Cir.Stmt.while{c, body})
      +h2b = N.le_trans(2n+CS.NS(body), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n), nsw,
        N.le_rw_r(2n+CS.NS(body), 1n+Nat.add(CS.NE(c), 1n+CS.NS(body)), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n),
          Z.add.comm(1n, Nat.add(CS.NE(c), 1n+CS.NS(body))), N.le_add_l(CS.NE(c), 1n+CS.NS(body))),
        N.le_add_r(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n), 1n))
      +hb = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, body, 2n+d, [Wa.Wasm.Instr.br{0}], M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 2n, CS.NS(body), nsw, MD, h2b, hd), okb, Unit{})
      ({==}, (({==}, (u.expr.code_ok(funcs, base, baseN, oom, regs, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1}, Cr.Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}}, 2n+d, 0n, hb), Unit{})), hacc))
    case Cr.Cir.Stmt.call{+fn, +args, +dsts, +oom_zero}:
      +htf = u.ns.tofrom2(d, CS.NS(Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}), MD, hd)
      +hcall = u.call.code_ok.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), funcs, in_func, base, baseN, oom, regs, d, acc, M, MD,
        fn, args, dsts, oom_zero, u.eb.strip(in_func, base, baseN, oom, eb), hokf, hooms, hM, htf, {==}, ok, hacc)
      u.exprs.code_ok(funcs, base, baseN, oom, regs, args,
        Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))},
        d, 0n, (%Equal.sym(Nat, Nat.add(List.length(&2, Cr.Cir.Expr, args), 0n), List.length(&2, Cr.Cir.Expr, args), N.add_zero(List.length(&2, Cr.Cir.Expr, args))) :
          u.CodeOk(funcs, base, baseN, oom, regs, Con{Wa.Wasm.Instr.call{U32.add(5, fn)}, Cr.Cir.code.pops(base, dsts, Cr.Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))}, d, _); hcall))
    case Cr.Cir.Stmt.halt{+s0}:
      ({==}, (u.halt.res.code_ok(funcs, base, baseN, oom, regs, U32.is_zero(s0), d), hacc))

def u.run_pre.ok(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32,
  +mok: u.MOk(prog, regs, funcs, M, MD)) -> u.RunPreCode(funcs, regs, M.body(Cr.Cir.run(prog, regs, k))):
  (hokp, m1) = mok
  (hokf, m2) = m1
  (hooms, m3) = m2
  (hregs, m4) = m3
  (_, m5) = m4
  (_, m6) = m5
  (vMD, hN) = m6
  +hns = N.le_trans(4n+CS.NS(prog), 4n+N.D(20n, 1n), U32.to_nat(MD),
    N.le_trans(CS.NS(prog), Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n), N.le_add_r(CS.NS(prog), CS.NFs(funcs)), hN),
    u.p20.max(MD, vMD))
  ({==}, ({==}, u.stmt.code_ok(funcs, False{}, 8, 8n, Nil{}, regs, prog, 0n, Nil{}, M, MD,
    Inl{({==}, ({==}, ({==}, {==})))}, hokf, hooms, hregs, hns, hokp, Unit{})))
