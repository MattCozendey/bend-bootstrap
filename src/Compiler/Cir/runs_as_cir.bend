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
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Codegen/impl.bend as Cg
import ../Codegen/spec.bend as CgS
import ../Codegen/proof.bend as CgP
import ../Codegen/valid.bend as CV
import ../Codegen/size.bend as CSz
import ../Codegen/round.bend as CR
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
import ./simulation_stmt.bend as T
import ./simulation_alloc_run.bend as AF
import ./simulation_start_memory.bend as IN
import ./simulation_host.bend as H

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

# Module-level bounds needed for u.lockstep (M, MD, B kept as variables so no big Nat is ever expanded)
def u.MOk(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat) -> Data:
  S.P2({V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  S.P2({V.ok.funcs(funcs, funcs) == True{} : Bool},
  S.P2(CS.OomsOk(funcs),
  S.P2(N.Le(8n+regs, U32.to_nat(M)),
  S.P2(V.funcs.le(funcs, M),
  S.P2(N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  S.P2(N.Le(4n+B, U32.to_nat(MD)),
       N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), B))))))))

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
  +eb = Equal.cong(Nat, Bool, z => Nat.is_eq(0n, z), 0n, 1n+n, e)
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
      +q = {1n+List.length(&2, U32, orest) : Nat}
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
      +h1e = N.le_rw_l(Nat.add(CS.NS(e), 1n), 1n+CS.NS(e), nsif, Z.add.comm(CS.NS(e), 1n),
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
      +h1i = N.le_rw_l(Nat.add(CS.NS(inner), 1n), 1n+CS.NS(inner), nsa, Z.add.comm(CS.NS(inner), 1n),
        Z.le.add_r(CS.NS(inner), Nat.add(CS.NS(inner), CS.NS(body)), 1n, N.le_add_r(CS.NS(inner), CS.NS(body))))
      +h1b = N.le_rw_l(Nat.add(CS.NS(body), 1n), 1n+CS.NS(body), nsa, Z.add.comm(CS.NS(body), 1n),
        Z.le.add_r(CS.NS(body), Nat.add(CS.NS(inner), CS.NS(body)), 1n, N.le_add_l(CS.NS(inner), CS.NS(body))))
      +hb = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}], M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(body), nsa, MD, h1b, hd), okb, Unit{})
      +hi = u.stmt.code_ok(funcs, in_func, base, baseN, oom, regs, inner, 1n+d, Cr.Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]), M, MD, eb, hokf, hooms, hM, u.ns.le_shift(d, 1n, CS.NS(inner), nsa, MD, h1i, hd), oki, hb)
      ({==}, (hi, hacc))
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      +oki = u.and.l(V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(in_func, True{}, funcs, other, regs, 1n+d), ok)
      +oko = u.and.r(V.ok.stmt.go(in_func, True{}, funcs, inner, regs, 1n+d), V.ok.stmt.go(in_func, True{}, funcs, other, regs, 1n+d), ok)
      +nss = CS.NS(Cr.Cir.Stmt.switch_end{inner, other})
      +h1i = N.le_rw_l(Nat.add(CS.NS(inner), 1n), 1n+CS.NS(inner), nss, Z.add.comm(CS.NS(inner), 1n),
        Z.le.add_r(CS.NS(inner), Nat.add(CS.NS(inner), CS.NS(other)), 1n, N.le_add_r(CS.NS(inner), CS.NS(other))))
      +h1o = N.le_rw_l(Nat.add(CS.NS(other), 1n), 1n+CS.NS(other), nss, Z.add.comm(CS.NS(other), 1n),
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

def u.run_pre.ok(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B)) -> u.RunPreCode(funcs, regs, M.body(Cr.Cir.run(prog, regs, k))):
  (hokp, m1) = mok
  (hokf, m2) = m1
  (hooms, m3) = m2
  (hregs, m4) = m3
  (_, m5) = m4
  (_, m6) = m5
  (hBMD, hN) = m6
  +hns = N.le_trans(4n+CS.NS(prog), 4n+B, U32.to_nat(MD),
    N.le_trans(CS.NS(prog), Nat.add(CS.NS(prog), CS.NFs(funcs)), B, N.le_add_r(CS.NS(prog), CS.NFs(funcs)), hN),
    hBMD)
  ({==}, ({==}, u.stmt.code_ok(funcs, False{}, 8, 8n, Nil{}, regs, prog, 0n, Nil{}, M, MD,
    Inl{({==}, ({==}, ({==}, {==})))}, hokf, hooms, hregs, hns, hokp, Unit{})))


# Section 5: Step preservation of u.FullInv
# -----------------------------------------

def u.len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +t}: Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, t, ys)), Nat.add(List.length(&2, A, t), List.length(&2, A, ys)), u.len.app(A, t, ys))

def u.drop.nil(-A: Data, n: Nat) -> {List.drop(&2, A, Nil{}, n) == Nil{} : List<&2, A>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def u.StepPres.done(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, callers: List<&2, Wa.Wasm.Frame>, +rs: List<&2, U32>) -> Data:
  match callers:
    case Nil{}: Unit
    case Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals}, rest})

def u.StepPres(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +callers: List<&2, Wa.Wasm.Frame>, st: Wa.Wasm.Step) -> Data:
  match st:
    case Wa.Wasm.Step.next{f2, _}: u.FullInv(ts, funcs, Con{f2, callers})
    case Wa.Wasm.Step.call{callee, caller, _}: u.FullInv(ts, funcs, Con{callee, Con{caller, callers}})
    case Wa.Wasm.Step.done{rs, _}: u.StepPres.done(ts, funcs, callers, rs)
    case Wa.Wasm.Step.trap{_}: Unit

def u.body.restack0(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>,
  +res: Nat, +regs: Nat, +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +stack2: List<&2, U32>, +locals: List<&2, U32>,
  hb: u.BodyFrame(ts, funcs, base, baseN, oom, res, regs, 0n, Wa.Wasm.Frame{code, labels, results, stack, locals})) ->
  u.BodyFrame(ts, funcs, base, baseN, oom, res, regs, 0n, Wa.Wasm.Frame{code, labels, results, stack2, locals}):
  (bk, b1) = hb
  (er, b2) = b1
  (el, b3) = b2
  (_, b4) = b3
  (bk, (er, (el, (N.le_zero(List.length(&2, U32, stack2)), b4))))

def u.fallible.restack0(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +stack2: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  hf: u.FallibleStack(ts, funcs, 0n, Wa.Wasm.Frame{code, labels, results, stack, locals}, callers)) ->
  u.FallibleStack(ts, funcs, 0n, Wa.Wasm.Frame{code, labels, results, stack2, locals}, callers):
  match hf:
    case Inl{p}: Inl{p}
    case Inr{h1}:
      match h1:
        case Inl{p}:
          (+regs, p1) = p
          (ec, hb) = p1
          Inr{Inl{(regs, (ec, u.body.restack0(ts, funcs, 8, 8n, Nil{}, 1n, regs, code, labels, results, stack, stack2, locals, hb)))}}
        case Inr{h2}:
          match h2:
            case Inl{p}:
              (+orest, p1) = p
              (+regs, p2) = p1
              (hb, hc) = p2
              Inr{Inr{Inl{(orest, (regs, (u.body.restack0(ts, funcs, 0, 0n, Con{0, orest}, 1n+List.length(&2, U32, orest), regs, code, labels, results, stack, stack2, locals, hb), hc)))}}}
            case Inr{h3}: Inr{Inr{Inr{h3}}}

def u.stack0.restack(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +stack2: List<&2, U32>, +locals: List<&2, U32>, +rest: List<&2, Wa.Wasm.Frame>,
  hs0: u.StackInv0(ts, funcs, Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, rest})) ->
  u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{code, labels, results, stack2, locals}, rest}):
  match hs0:
    case Inl{p}: Inl{p}
    case Inr{hf}: Inr{(0n, u.fallible.restack0(ts, funcs, code, labels, results, stack, stack2, locals, rest, hf))}

def u.callers.to_fallible(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +stack2: List<&2, U32>, +locals: List<&2, U32>, +rest: List<&2, Wa.Wasm.Frame>, +q: Nat,
  hc: u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, rest}, q)) ->
  u.FallibleStack(ts, funcs, 0n, Wa.Wasm.Frame{code, labels, results, stack2, locals}, rest):
  match hc:
    case Inl{p}:
      (_, p1) = p
      (er, p2) = p1
      (el, p3) = p2
      (ecode, p4) = p3
      (hlabs, hcr) = p4
      +hfmc = {(%Equal.sym(List<&2, Wa.Wasm.Instr>, code,
        [Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0},
         Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], ecode) :
        u.FnMakeCode(_, 1n); Unit{}) : u.FnMakeCode(code, 1n)}
      Inr{Inr{Inr{Inl{(er, (el, (hcr, Inr{(1n, (hfmc, hlabs))})))}}}}
    case Inr{h1}:
      match h1:
        case Inl{p}:
          (+regs, p1) = p
          (+d, p2) = p1
          (erest, p3) = p2
          (bk, p4) = p3
          (er, p5) = p4
          (el, p6) = p5
          (_, p7) = p6
          (_, p8) = p7
          (hcok, hlabs) = p8
          Inr{Inl{(regs, (erest, (bk, (er, (el, (N.le_zero(List.length(&2, U32, stack2)), Inl{(d, (hcok, hlabs))}))))))}}
        case Inr{p}:
          (+orest, p1) = p
          (+regs, p2) = p1
          (+d, p3) = p2
          (bk, p4) = p3
          (er, p5) = p4
          (el, p6) = p5
          (_, p7) = p6
          (_, p8) = p7
          (hcok, p9) = p8
          (hlabs, hcr) = p9
          Inr{Inr{Inl{(orest, (regs, ((bk, (er, (el, (N.le_zero(List.length(&2, U32, stack2)), Inl{(d, (hcok, hlabs))})))), hcr)))}}}

def u.callers.to_stack0(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  callers: List<&2, Wa.Wasm.Frame>, +q: Nat, hc: u.CallersInv(ts, funcs, callers, q)) ->
  u.StackInv0(ts, funcs, callers):
  match callers:
    case Nil{}: Unit{}
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      Inr{u.callers.to_fallible(ts, funcs, code, labels, results, stack, stack, locals, rest, q, hc)}

def u.done.from_stack0(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  callers: List<&2, Wa.Wasm.Frame>, +rs: List<&2, U32>, +mem: Wa.Wasm.Memory,
  hs0: u.StackInv0(ts, funcs, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.Step.done{rs, mem}):
  match callers:
    case Nil{}: Unit{}
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      u.stack0.restack(ts, funcs, code, labels, results, stack, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals, rest, hs0)

def u.done.from_callers(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  callers: List<&2, Wa.Wasm.Frame>, +rs: List<&2, U32>, +mem: Wa.Wasm.Memory, +q: Nat,
  hc: u.CallersInv(ts, funcs, callers, q)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.Step.done{rs, mem}):
  match callers:
    case Nil{}: Unit{}
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      Inr{(0n, u.callers.to_fallible(ts, funcs, code, labels, results, stack, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals, rest, q, hc))}

# Generic step preservation helpers for load, store, memory_grow
def u.peeked.pres(r: Wa.Wasm.Peek<U32>, +ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +callers: List<&2, Wa.Wasm.Frame>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>,
  h: @v: U32 -> u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, callers})) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.peeked(r, p, lim, gs, rest, labels, results, s, locals)):
  match r:
    case Wa.Wasm.Peek{v, _}: h(v)

def u.loaded.pres(ok: Bool, +wide: Bool, +ea: U32, +ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +callers: List<&2, Wa.Wasm.Frame>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, mem: Wa.Wasm.Memory,
  h: @v: U32 -> u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, callers})) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, mem)):
  match ok:
    case False{}: Unit{}
    case True{}:
      match mem:
        case Wa.Wasm.Memory{p, lim, gs, bytes}:
          u.peeked.pres(Wa.Wasm.load.of(wide, bytes, ea), ts, funcs, callers, p, lim, gs, rest, labels, results, s, locals, h)

def u.stored.pres(ok: Bool, +wide: Bool, +ea: U32, +v: U32, +ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +callers: List<&2, Wa.Wasm.Frame>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, mem: Wa.Wasm.Memory,
  h: u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, s, locals}, callers})) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, mem)):
  match ok:
    case False{}: Unit{}
    case True{}:
      match mem:
        case Wa.Wasm.Memory{_, _, _, _}: h

def u.grown.pres(ok: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  +ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +callers: List<&2, Wa.Wasm.Frame>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>,
  h: @v: U32 -> u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, callers})) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.grown(ok, p, n, lim, gs, bytes, rest, labels, results, s, locals)):
  match ok:
    case True{}: h(p)
    case False{}: h(4294967295)

def u.within.pres(in: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +bytes: Wa.Wasm.Bytes,
  +ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +callers: List<&2, Wa.Wasm.Frame>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>,
  h: @v: U32 -> u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, Con{v, s}, locals}, callers})) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.within(in, p, n, lim, gs, bytes, rest, labels, results, s, locals)):
  match in:
    case True{}: u.grown.pres(Wa.Wasm.grants(gs), p, n, lim, List.drop(&2, Bool, gs, 1n), bytes, ts, funcs, callers, rest, labels, results, s, locals, h)
    case False{}: u.grown.pres(False{}, p, n, lim, gs, bytes, ts, funcs, callers, rest, labels, results, s, locals, h)

def u.mok.hokf(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat, mok: u.MOk(prog, regs, funcs, M, MD, B)) -> {V.ok.funcs(funcs, funcs) == True{} : Bool}:
  (_, m1) = mok
  (hokf, _) = m1
  hokf

def u.mok.hooms(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat, mok: u.MOk(prog, regs, funcs, M, MD, B)) -> CS.OomsOk(funcs):
  (_, m1) = mok
  (_, m2) = m1
  (hooms, _) = m2
  hooms

def u.mok.hfle(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat, mok: u.MOk(prog, regs, funcs, M, MD, B)) -> V.funcs.le(funcs, M):
  (_, m1) = mok
  (_, m2) = m1
  (_, m3) = m2
  (_, m4) = m3
  (hfle, _) = m4
  hfle

def u.mok.hft(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat, mok: u.MOk(prog, regs, funcs, M, MD, B)) -> N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)):
  (_, m1) = mok
  (_, m2) = m1
  (_, m3) = m2
  (_, m4) = m3
  (_, m5) = m4
  (hft, _) = m5
  hft

def u.mok.hBMD(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat, mok: u.MOk(prog, regs, funcs, M, MD, B)) -> N.Le(4n+B, U32.to_nat(MD)):
  (_, m1) = mok
  (_, m2) = m1
  (_, m3) = m2
  (_, m4) = m3
  (_, m5) = m4
  (_, m6) = m5
  (hBMD, _) = m6
  hBMD

def u.mok.hN(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +M: U32, +MD: U32, +B: Nat, mok: u.MOk(prog, regs, funcs, M, MD, B)) -> N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), B):
  (_, m1) = mok
  (_, m2) = m1
  (_, m3) = m2
  (_, m4) = m3
  (_, m5) = m4
  (_, m6) = m5
  (_, hN) = m6
  hN

# Infallible callee call preservation
def u.infallible.step_call.fn(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), +idx: U32,
  +fn: U32, +p: Nat, +fregs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>,
  eidx: {idx == U32.add(5, fn) : U32},
  +ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, body, ret, Nil{}}} : Maybe<&2, Cr.Cir.Func>},
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hcaller: @+s2: List<&2, U32> -> u.StackInv0(M.mod.with.ts(funcs), funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers})) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), idx), rest, labels, results, stack, locals, mem)):
  +hokf = u.mok.hokf(prog, regs, funcs, M, MD, B, mok)
  +hft = u.mok.hft(prog, regs, funcs, M, MD, B, mok)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +ti = U32.from_nat(5n+U32.to_nat(fn))
  +bti = U32.from_nat(Nat.add(5n+List.length(&2, Cr.Cir.Func, funcs), U32.to_nat(fn)))
  +f = {Cr.Cir.Func{p, fregs, body, ret, Nil{}} : Cr.Cir.Func}
  +efat = u.fs.at.fn(prog, regs, funcs, k, fn, M, f, ef, hft)
  +etat = V.ts.at.fn(funcs, U32.to_nat(fn), M, p, fregs, body, ret, Nil{}, ef, hft)
  +hok1 = u.get.ok.func(funcs, funcs, U32.to_nat(fn), f, hokf, ef)
  +h1 = u.and.r(Nat.is_le(p, fregs), True{} && (V.ok.exprs(True{}, ret, fregs) && V.ok.stmt.go(True{}, False{}, funcs, body, fregs, 0n)), hok1)
  +hokb = u.and.r(V.ok.exprs(True{}, ret, fregs), V.ok.stmt.go(True{}, False{}, funcs, body, fregs, 0n), h1)
  +hng = u.stmt.no_grow(funcs, body, fregs, 0n, Cr.Cir.code.exprs(0, ret, Nil{}), hokb, u.exprs.no_grow(funcs, 0, ret, Nil{}, Unit{}))
  %Equal.sym(U32, idx, U32.add(5, fn), eidx) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, _), rest, labels, results, stack, locals, mem))
  %Equal.sym(Maybe<&2, Wa.Wasm.Func>, Wa.Wasm.func.at(fs, U32.add(5, fn)), Some{Cr.Cir.func.compile(f, ti, bti)}, efat) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, _, rest, labels, results, stack, locals, mem))
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.type.at(ts, ti), Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, ret)}}, etat) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call.of(_, Nat.sub(fregs, p), M.body(Cr.Cir.func.compile(f, ti, bti)), rest, labels, results, stack, locals, mem))
  Inl{((hng, Unit{}), (Unit{}, hcaller(List.drop(&2, U32, stack, p))))}

def u.infallible.step_call(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), +idx: U32, hinf: u.IsInfallible(funcs, idx),
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hcaller: @+s2: List<&2, U32> -> u.StackInv0(M.mod.with.ts(funcs), funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers})) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), idx), rest, labels, results, stack, locals, mem)):
  match hinf:
    case Inl{e4}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      %Equal.sym(U32, idx, 4, e4) :
        u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, _), rest, labels, results, stack, locals, mem))
      Inl{(u.fn_release.ok(funcs), (Unit{}, hcaller(List.drop(&2, U32, stack, 1n))))}
    case Inr{r}:
      (+fn, r1) = r
      (+p, r2) = r1
      (+fregs, r3) = r2
      (+body, r4) = r3
      (+ret, r5) = r4
      (eidx, ef) = r5
      u.infallible.step_call.fn(prog, regs, funcs, k, M, MD, B, mok, idx, fn, p, fregs, body, ret, eidx, ef, rest, labels, results, stack, locals, callers, mem, hcaller)

# NoGrow frame step preservation
def u.nogrow.drop(+funcs: List<&2, Cr.Cir.Func>, ls: List<&2, Wa.Wasm.Label>, n: Nat, hnl: u.NoGrowLabs(funcs, ls)) ->
  u.NoGrowLabs(funcs, List.drop(&2, Wa.Wasm.Label, ls, n)):
  match ls n:
    case Nil{} 0n: Unit{}
    case Nil{} 1n+_: Unit{}
    case Con{_, _} 0n: hnl
    case Con{Wa.Wasm.Label{_, _, _, _}, outer} 1n+q:
      (_, h1) = hnl
      (_, ho) = h1
      u.nogrow.drop(funcs, outer, q, ho)

def u.nogrow.br(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, ls: List<&2, Wa.Wasm.Label>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hnl: u.NoGrowLabs(funcs, ls), hs0: u.StackInv0(ts, funcs, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, results, stack, locals, mem)):
  match ls:
    case Nil{}: u.done.from_stack0(ts, funcs, callers, Wa.Wasm.results(stack, results), mem, hs0)
    case Con{Wa.Wasm.Label{_, lp, _, _}, _}:
      match lp:
        case None{}:
          (haf, h1) = hnl
          (_, ho) = h1
          Inl{(haf, (ho, hs0))}
        case Some{+body}:
          (haf, h1) = hnl
          (+hlp, ho) = h1
          Inl{(hlp, ((haf, (hlp, ho)), hs0))}

def u.nogrow.br_if(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, z: Bool, +l: U32,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hng: u.NoGrow(funcs, rest), hnl: u.NoGrowLabs(funcs, labels), hs0: u.StackInv0(ts, funcs, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br_if.if(z, l, rest, labels, results, s, locals, mem)):
  match z:
    case True{}: Inl{(hng, (hnl, hs0))}
    case False{}: u.nogrow.br(ts, funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, callers, mem,
      u.nogrow.drop(funcs, labels, U32.to_nat(l), hnl), hs0)

def u.nogrow.block(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, t: Maybe<&2, Wa.Wasm.Type>,
  lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +body: List<&2, Wa.Wasm.Instr>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hb: u.NoGrow(funcs, body), hr: u.NoGrow(funcs, rest), hlp: u.NoGrowOpt(funcs, lp),
  hnl: u.NoGrowLabs(funcs, labels), hs0: u.StackInv0(ts, funcs, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.block(t, lp, body, rest, labels, results, stack, locals, mem)):
  match t:
    case None{}: Unit{}
    case Some{Wa.Wasm.Type{_, _}}:
      match lp:
        case None{}: Inl{(hb, ((hr, (Unit{}, hnl)), hs0))}
        case Some{_}: Inl{(hb, ((hr, (hlp, hnl)), hs0))}

def u.nogrow.step_inv(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hng: u.NoGrow(funcs, code), hnl: u.NoGrowLabs(funcs, labels), hs0: u.StackInv0(M.mod.with.ts(funcs), funcs, callers)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Wa.Wasm.Frame{code, labels, results, stack, locals}, mem)):
  match code:
    case Nil{}:
      match labels:
        case Nil{}: u.done.from_stack0(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.results(stack, results), mem, hs0)
        case Con{Wa.Wasm.Label{_, _, _, _}, _}:
          (haf, h1) = hnl
          (_, ho) = h1
          Inl{(haf, (ho, hs0))}
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{_}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.local_get{_}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.memory_size{}:
          match mem:
            case Wa.Wasm.Memory{_, _, _, _}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.local_set{_}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, _}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.local_tee{_}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, _}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.op{_}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{_, Con{_, _}}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, _}: Inl{(hng, (hnl, hs0))}
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => Inl{(hng, (hnl, hs0))})
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => Inl{(hng, (hnl, hs0))})
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, Inl{(hng, (hnl, hs0))})
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, Inl{(hng, (hnl, hs0))})
        case Wa.Wasm.Instr.memory_grow{}:
          Empty.absurd(u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.grow(rest, labels, results, stack, locals, mem)), hng)
        case Wa.Wasm.Instr.block{+bt, +body}:
          (hb, hr) = hng
          u.nogrow.block(M.mod.with.ts(funcs), funcs, Wa.Wasm.blocktype(M.mod.with.ts(funcs), bt), None{}, body, rest, labels, results, stack, locals, callers, mem, hb, hr, Unit{}, hnl, hs0)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          (+hb, hr) = hng
          u.nogrow.block(M.mod.with.ts(funcs), funcs, Wa.Wasm.blocktype(M.mod.with.ts(funcs), bt), Some{body}, body, rest, labels, results, stack, locals, callers, mem, hb, hr, hb, hnl, hs0)
        case Wa.Wasm.Instr.br{+l}:
          u.nogrow.br(M.mod.with.ts(funcs), funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, callers, mem,
            u.nogrow.drop(funcs, labels, U32.to_nat(l), hnl), hs0)
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+c, +s}:
              u.nogrow.br_if(M.mod.with.ts(funcs), funcs, U32.is_zero(c), l, rest, labels, results, s, locals, callers, mem, hng, hnl, hs0)
        case Wa.Wasm.Instr.br_table{+ls, +d}:
          match stack:
            case Nil{}: Unit{}
            case Con{+i, +s}:
              +t = Wa.Wasm.br_table.target(ls, i, d)
              u.nogrow.br(M.mod.with.ts(funcs), funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(t)), results, s, locals, callers, mem,
                u.nogrow.drop(funcs, labels, U32.to_nat(t), hnl), hs0)
        case Wa.Wasm.Instr.call{+idx}:
          (hinf, hrest) = hng
          u.infallible.step_call(prog, regs, funcs, k, M, MD, B, mok, idx, hinf, rest, labels, results, stack, locals, callers, mem,
            +s2 => Inl{(hrest, (hnl, hs0))})

# RunPre frame step preservation
def u.run_pre.mk(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat,
  +code: List<&2, Wa.Wasm.Instr>, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +el: {List.length(&2, U32, locals) == 8n+regs : Nat}, +hrp: u.RunPreCode(funcs, regs, code)) ->
  u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{code, Nil{}, 1n, stack, locals}, Nil{}}):
  Inr{(0n, Inl{(regs, ({==}, ({==}, ({==}, (el, hrp)))))})}

def u.run_pre.br_if(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat, z: Bool, +l: U32,
  +rest: List<&2, Wa.Wasm.Instr>, +s: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory,
  el: {List.length(&2, U32, locals) == 8n+regs : Nat}, hrp: u.RunPreCode(funcs, regs, rest)) ->
  u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.br_if.if(z, l, rest, Nil{}, 1n, s, locals, mem)):
  match z:
    case True{}: u.run_pre.mk(ts, funcs, regs, rest, s, locals, el, hrp)
    case False{}:
      %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, Nil{}, U32.to_nat(l)), Nil{}, u.drop.nil(Wa.Wasm.Label, U32.to_nat(l))) :
        u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.br(_, 1n, s, locals, mem))
      Unit{}

def u.run_pre.step_inv(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>, +regs: Nat,
  code: List<&2, Wa.Wasm.Instr>, +stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory,
  +el: {List.length(&2, U32, locals) == 8n+regs : Nat}, hrp: u.RunPreCode(funcs, regs, code)) ->
  u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, Nil{}, 1n, stack, locals}, mem)):
  match code:
    case Nil{}: Unit{}
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+v}: u.run_pre.mk(ts, funcs, regs, rest, Con{v, stack}, locals, el, hrp)
        case Wa.Wasm.Instr.local_get{+i}: u.run_pre.mk(ts, funcs, regs, rest, Con{Maybe.default(&2, U32, List.get(&2, U32, locals, U32.to_nat(i)), 0), stack}, locals, el, hrp)
        case Wa.Wasm.Instr.memory_size{}:
          match mem:
            case Wa.Wasm.Memory{p, _, _, _}: u.run_pre.mk(ts, funcs, regs, rest, Con{p, stack}, locals, el, hrp)
        case Wa.Wasm.Instr.local_set{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}:
              u.run_pre.mk(ts, funcs, regs, rest, s, List.set(&2, U32, locals, U32.to_nat(i), v),
                Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), 8n+regs,
                  u.len.set(locals, U32.to_nat(i), v), el), hrp)
        case Wa.Wasm.Instr.local_tee{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}:
              u.run_pre.mk(ts, funcs, regs, rest, Con{v, s}, List.set(&2, U32, locals, U32.to_nat(i), v),
                Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), 8n+regs,
                  u.len.set(locals, U32.to_nat(i), v), el), hrp)
        case Wa.Wasm.Instr.op{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+b, Con{+a, +s}}: u.run_pre.mk(ts, funcs, regs, rest, Con{Wa.Wasm.op(o, a, b), s}, locals, el, hrp)
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}: u.run_pre.mk(ts, funcs, regs, rest, Con{Bool.to_u32(U32.is_zero(a)), s}, locals, el, hrp)
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), ts, funcs, Nil{}, rest, Nil{}, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => u.run_pre.mk(ts, funcs, regs, rest, Con{v, s}, locals, el, hrp))
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), ts, funcs, Nil{}, rest, Nil{}, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => u.run_pre.mk(ts, funcs, regs, rest, Con{v, s}, locals, el, hrp))
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, ts, funcs, Nil{}, rest, Nil{}, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, u.run_pre.mk(ts, funcs, regs, rest, s, locals, el, hrp))
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, ts, funcs, Nil{}, rest, Nil{}, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, u.run_pre.mk(ts, funcs, regs, rest, s, locals, el, hrp))
        case Wa.Wasm.Instr.memory_grow{}:
          Empty.absurd(u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.grow(rest, Nil{}, 1n, stack, locals, mem)), hrp)
        case Wa.Wasm.Instr.call{+idx}:
          Empty.absurd(u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, idx), rest, Nil{}, 1n, stack, locals, mem)), hrp)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          Empty.absurd(u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.block(Wa.Wasm.blocktype(ts, bt), Some{body}, body, rest, Nil{}, 1n, stack, locals, mem)), hrp)
        case Wa.Wasm.Instr.block{+bt, +body}:
          (ebt, p1) = hrp
          (erest, hcok) = p1
          %Equal.sym(Wa.Wasm.Blocktype, bt, Wa.Wasm.Blocktype.empty{}, ebt) :
            u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.block(Wa.Wasm.blocktype(ts, _), None{}, body, rest, Nil{}, 1n, stack, locals, mem))
          Inr{(0n, Inr{Inl{(regs, ({==}, (({==}, ({==}, {==})), ({==}, (el, (N.le_zero(List.length(&2, U32, stack)), Inl{(0n, (hcok, ({==}, ({==}, erest))))}))))))}})}
        case Wa.Wasm.Instr.br{+l}:
          %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, Nil{}, U32.to_nat(l)), Nil{}, u.drop.nil(Wa.Wasm.Label, U32.to_nat(l))) :
            u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.br(_, 1n, stack, locals, mem))
          Unit{}
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+c, +s}: u.run_pre.br_if(ts, funcs, regs, U32.is_zero(c), l, rest, s, locals, mem, el, hrp)
        case Wa.Wasm.Instr.br_table{+ls, +d}:
          match stack:
            case Nil{}: Unit{}
            case Con{+i, +s}:
              +t = Wa.Wasm.br_table.target(ls, i, d)
              %Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, Nil{}, U32.to_nat(t)), Nil{}, u.drop.nil(Wa.Wasm.Label, U32.to_nat(t))) :
                u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step.br(_, 1n, s, locals, mem))
              Unit{}

# FnAlloc step preservation
def u.fn_alloc.mk(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +d: Nat,
  hc: u.CallersInv(ts, funcs, callers, 1n), hcode: u.FnAllocCode(code, d), hlabs: u.FnAllocLabs(d, labels)) ->
  u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{code, labels, 1n, stack, locals}, callers}):
  Inr{(0n, Inr{Inr{Inr{Inr{({==}, (hc, Inr{(d, (hcode, hlabs))}))}}}})}

def u.fn_alloc.drop(n: Nat, d: Nat, ls: List<&2, Wa.Wasm.Label>, hlabs: u.FnAllocLabs(d, ls)) ->
  S.OR({List.drop(&2, Wa.Wasm.Label, ls, n) == Nil{} : List<&2, Wa.Wasm.Label>},
    S.EX(d2 => u.FnAllocLabs(d2, List.drop(&2, Wa.Wasm.Label, ls, n)))):
  match n:
    case 0n:
      match ls:
        case Nil{}: Inl{{==}}
        case Con{_, _}: Inr{(d, hlabs)}
    case 1n+q:
      match d ls:
        case 0n Nil{}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.FnAllocLabs(d2, List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q)))), hlabs)
        case 0n Con{Wa.Wasm.Label{_, _, _, _}, Nil{}}: Inl{u.drop.nil(Wa.Wasm.Label, q)}
        case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, ls, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.FnAllocLabs(d2, List.drop(&2, Wa.Wasm.Label, ls, 1n+q)))), hlabs)
        case 1n+_ Nil{}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.FnAllocLabs(d2, List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q)))), hlabs)
        case 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
          (_, h1) = hlabs
          (_, ho) = h1
          u.fn_alloc.drop(q, p, outer, ho)

def u.fn_alloc.br.in(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, d2: Nat, ls: List<&2, Wa.Wasm.Label>,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hc: u.CallersInv(ts, funcs, callers, 1n), hl: u.FnAllocLabs(d2, ls)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, 1n, stack, locals, mem)):
  match d2 ls:
    case 0n Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(Nil{}, 1n, stack, locals, mem)), hl)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
      (_, p1) = hl
      (elp, eaf) = p1
      +kept = List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) :
        u.StepPres(ts, funcs, callers, Wa.Wasm.step.br.to(n, _, af, hh, Nil{}, 1n, kept, locals, mem))
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{_, Nil{}, 1n, kept, locals}, callers})
      Inl{(Unit{}, (Unit{}, u.callers.to_stack0(ts, funcs, callers, 1n, hc)))}
    case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, 1n, stack, locals, mem)), hl)
    case 1n+_ Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(Nil{}, 1n, stack, locals, mem)), hl)
    case 1n+p Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, +outer}:
      (elp, p1) = hl
      (haf, ho) = p1
      +kept = List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) :
        u.StepPres(ts, funcs, callers, Wa.Wasm.step.br.to(n, _, af, hh, outer, 1n, kept, locals, mem))
      u.fn_alloc.mk(ts, funcs, af, outer, kept, locals, callers, p, hc, haf, ho)

def u.fn_alloc.br(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +ls: List<&2, Wa.Wasm.Label>,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hc: u.CallersInv(ts, funcs, callers, 1n),
  hd: S.OR({ls == Nil{} : List<&2, Wa.Wasm.Label>}, S.EX(d2 => u.FnAllocLabs(d2, ls)))) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, 1n, stack, locals, mem)):
  match hd:
    case Inl{enil}:
      %Equal.sym(List<&2, Wa.Wasm.Label>, ls, Nil{}, enil) : u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(_, 1n, stack, locals, mem))
      u.done.from_callers(ts, funcs, callers, Wa.Wasm.results(stack, 1n), mem, 1n, hc)
    case Inr{r}:
      (d2, hl) = r
      u.fn_alloc.br.in(ts, funcs, d2, ls, stack, locals, callers, mem, hc, hl)

def u.fn_alloc.br_if(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, z: Bool, +l: U32,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, +d: Nat,
  hc: u.CallersInv(ts, funcs, callers, 1n), hcode: u.FnAllocCode(rest, d), hlabs: u.FnAllocLabs(d, labels)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br_if.if(z, l, rest, labels, 1n, s, locals, mem)):
  match z:
    case True{}: u.fn_alloc.mk(ts, funcs, rest, labels, s, locals, callers, d, hc, hcode, hlabs)
    case False{}: u.fn_alloc.br(ts, funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), s, locals, callers, mem, hc,
      u.fn_alloc.drop(U32.to_nat(l), d, labels, hlabs))

def u.fn_alloc.end(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, d: Nat, labels: List<&2, Wa.Wasm.Label>,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hc: u.CallersInv(ts, funcs, callers, 1n), hlabs: u.FnAllocLabs(d, labels)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(labels, 1n, stack, locals, mem)):
  match d labels:
    case 0n Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(Nil{}, 1n, stack, locals, mem)), hlabs)
    case 0n Con{Wa.Wasm.Label{_, _, af, _}, Nil{}}:
      (_, p1) = hlabs
      (_, eaf) = p1
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{_, Nil{}, 1n, stack, locals}, callers})
      Inl{(Unit{}, (Unit{}, u.callers.to_stack0(ts, funcs, callers, 1n, hc)))}
    case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(labels, 1n, stack, locals, mem)), hlabs)
    case 1n+_ Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(Nil{}, 1n, stack, locals, mem)), hlabs)
    case 1n+p Con{Wa.Wasm.Label{_, _, af, _}, outer}:
      (_, p1) = hlabs
      (haf, ho) = p1
      u.fn_alloc.mk(ts, funcs, af, outer, stack, locals, callers, p, hc, haf, ho)

def u.fn_alloc.step_inv(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, +d: Nat,
  hc: u.CallersInv(ts, funcs, callers, 1n), hcode: u.FnAllocCode(code, d), hlabs: u.FnAllocLabs(d, labels)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, labels, 1n, stack, locals}, mem)):
  match code:
    case Nil{}: u.fn_alloc.end(ts, funcs, d, labels, stack, locals, callers, mem, hc, hlabs)
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+v}: u.fn_alloc.mk(ts, funcs, rest, labels, Con{v, stack}, locals, callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.local_get{+i}: u.fn_alloc.mk(ts, funcs, rest, labels, Con{Maybe.default(&2, U32, List.get(&2, U32, locals, U32.to_nat(i)), 0), stack}, locals, callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.memory_size{}:
          match mem:
            case Wa.Wasm.Memory{p, _, _, _}: u.fn_alloc.mk(ts, funcs, rest, labels, Con{p, stack}, locals, callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.local_set{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}: u.fn_alloc.mk(ts, funcs, rest, labels, s, List.set(&2, U32, locals, U32.to_nat(i), v), callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.local_tee{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}: u.fn_alloc.mk(ts, funcs, rest, labels, Con{v, s}, List.set(&2, U32, locals, U32.to_nat(i), v), callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.op{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+b, Con{+a, +s}}: u.fn_alloc.mk(ts, funcs, rest, labels, Con{Wa.Wasm.op(o, a, b), s}, locals, callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}: u.fn_alloc.mk(ts, funcs, rest, labels, Con{Bool.to_u32(U32.is_zero(a)), s}, locals, callers, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), ts, funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => u.fn_alloc.mk(ts, funcs, rest, labels, Con{v, s}, locals, callers, d, hc, hcode, hlabs))
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), ts, funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => u.fn_alloc.mk(ts, funcs, rest, labels, Con{v, s}, locals, callers, d, hc, hcode, hlabs))
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, ts, funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, u.fn_alloc.mk(ts, funcs, rest, labels, s, locals, callers, d, hc, hcode, hlabs))
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, ts, funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, u.fn_alloc.mk(ts, funcs, rest, labels, s, locals, callers, d, hc, hcode, hlabs))
        case Wa.Wasm.Instr.memory_grow{}:
          match stack:
            case Nil{}: Unit{}
            case Con{+delta, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  (ed1, erest) = hcode
                  +hr = {(%Equal.sym(List<&2, Wa.Wasm.Instr>, rest,
                    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0},
                     Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], erest) : u.FnAllocCode(_, d); Unit{}) : u.FnAllocCode(rest, d)}
                  +n = U32.add(p, delta)
                  u.within.pres(U32.is_ge(n, p) && U32.is_le(n, lim), p, n, lim, gs, bytes, ts, funcs, callers, rest, labels, 1n, s, locals,
                    v => u.fn_alloc.mk(ts, funcs, rest, labels, Con{v, s}, locals, callers, d, hc, hr, hlabs))
        case Wa.Wasm.Instr.call{+idx}:
          Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, idx), rest, labels, 1n, stack, locals, mem)), hcode)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.block(Wa.Wasm.blocktype(ts, bt), Some{body}, body, rest, labels, 1n, stack, locals, mem)), hcode)
        case Wa.Wasm.Instr.block{+bt, +body}:
          (ebt, p1) = hcode
          (hb, hr) = p1
          %Equal.sym(Wa.Wasm.Blocktype, bt, Wa.Wasm.Blocktype.empty{}, ebt) :
            u.StepPres(ts, funcs, callers, Wa.Wasm.step.block(Wa.Wasm.blocktype(ts, _), None{}, body, rest, labels, 1n, stack, locals, mem))
          u.fn_alloc.mk(ts, funcs, body, Con{Wa.Wasm.Label{0n, None{}, rest, Nat.sub(List.length(&2, U32, stack), 0n)}, labels}, stack, locals, callers, 1n+d, hc, hb, ({==}, (hr, hlabs)))
        case Wa.Wasm.Instr.br{+l}:
          u.fn_alloc.br(ts, funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), stack, locals, callers, mem, hc,
            u.fn_alloc.drop(U32.to_nat(l), d, labels, hlabs))
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+c, +s}: u.fn_alloc.br_if(ts, funcs, U32.is_zero(c), l, rest, labels, s, locals, callers, mem, d, hc, hcode, hlabs)
        case Wa.Wasm.Instr.br_table{+ls, +def_l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+i, +s}:
              +t = Wa.Wasm.br_table.target(ls, i, def_l)
              u.fn_alloc.br(ts, funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(t)), s, locals, callers, mem, hc,
                u.fn_alloc.drop(U32.to_nat(t), d, labels, hlabs))

# FnMake step preservation
def u.fn_make.mk(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +d: Nat,
  el: {List.length(&2, U32, locals) == 6n : Nat}, hc: u.CallersInv(ts, funcs, callers, 1n),
  hcode: u.FnMakeCode(code, d), hlabs: u.FnMakeLabs(d, labels)) ->
  u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{code, labels, 1n, stack, locals}, callers}):
  Inr{(0n, Inr{Inr{Inr{Inl{({==}, (el, (hc, Inr{(d, (hcode, hlabs))})))}}}})}

def u.fn_make.drop(n: Nat, d: Nat, ls: List<&2, Wa.Wasm.Label>, hlabs: u.FnMakeLabs(d, ls)) ->
  S.OR({List.drop(&2, Wa.Wasm.Label, ls, n) == Nil{} : List<&2, Wa.Wasm.Label>},
    S.EX(d2 => u.FnMakeLabs(d2, List.drop(&2, Wa.Wasm.Label, ls, n)))):
  match n:
    case 0n:
      match ls:
        case Nil{}: Inl{{==}}
        case Con{_, _}: Inr{(d, hlabs)}
    case 1n+q:
      match d ls:
        case 0n Nil{}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.FnMakeLabs(d2, List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q)))), hlabs)
        case 0n Con{Wa.Wasm.Label{_, _, _, _}, Nil{}}: Inl{u.drop.nil(Wa.Wasm.Label, q)}
        case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, ls, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.FnMakeLabs(d2, List.drop(&2, Wa.Wasm.Label, ls, 1n+q)))), hlabs)
        case 1n+_ Nil{}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.FnMakeLabs(d2, List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q)))), hlabs)
        case 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
          (_, h1) = hlabs
          (_, ho) = h1
          u.fn_make.drop(q, p, outer, ho)

def u.fn_make.br.in(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, d2: Nat, ls: List<&2, Wa.Wasm.Label>,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  el: {List.length(&2, U32, locals) == 6n : Nat}, hc: u.CallersInv(ts, funcs, callers, 1n), hl: u.FnMakeLabs(d2, ls)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, 1n, stack, locals, mem)):
  match d2 ls:
    case 0n Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(Nil{}, 1n, stack, locals, mem)), hl)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
      (_, p1) = hl
      (elp, eaf) = p1
      +kept = List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) :
        u.StepPres(ts, funcs, callers, Wa.Wasm.step.br.to(n, _, af, hh, Nil{}, 1n, kept, locals, mem))
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{_, Nil{}, 1n, kept, locals}, callers})
      Inl{(Unit{}, (Unit{}, u.callers.to_stack0(ts, funcs, callers, 1n, hc)))}
    case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, 1n, stack, locals, mem)), hl)
    case 1n+_ Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(Nil{}, 1n, stack, locals, mem)), hl)
    case 1n+p Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, +outer}:
      (elp, p1) = hl
      (haf, ho) = p1
      +kept = List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) :
        u.StepPres(ts, funcs, callers, Wa.Wasm.step.br.to(n, _, af, hh, outer, 1n, kept, locals, mem))
      u.fn_make.mk(ts, funcs, af, outer, kept, locals, callers, p, el, hc, haf, ho)

def u.fn_make.br(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +ls: List<&2, Wa.Wasm.Label>,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  el: {List.length(&2, U32, locals) == 6n : Nat}, hc: u.CallersInv(ts, funcs, callers, 1n),
  hd: S.OR({ls == Nil{} : List<&2, Wa.Wasm.Label>}, S.EX(d2 => u.FnMakeLabs(d2, ls)))) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, 1n, stack, locals, mem)):
  match hd:
    case Inl{enil}:
      %Equal.sym(List<&2, Wa.Wasm.Label>, ls, Nil{}, enil) : u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(_, 1n, stack, locals, mem))
      u.done.from_callers(ts, funcs, callers, Wa.Wasm.results(stack, 1n), mem, 1n, hc)
    case Inr{r}:
      (d2, hl) = r
      u.fn_make.br.in(ts, funcs, d2, ls, stack, locals, callers, mem, el, hc, hl)

def u.fn_make.br_if(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, z: Bool, +l: U32,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +s: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, +d: Nat,
  el: {List.length(&2, U32, locals) == 6n : Nat}, hc: u.CallersInv(ts, funcs, callers, 1n),
  hcode: u.FnMakeCode(rest, d), hlabs: u.FnMakeLabs(d, labels)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br_if.if(z, l, rest, labels, 1n, s, locals, mem)):
  match z:
    case True{}: u.fn_make.mk(ts, funcs, rest, labels, s, locals, callers, d, el, hc, hcode, hlabs)
    case False{}: u.fn_make.br(ts, funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), s, locals, callers, mem, el, hc,
      u.fn_make.drop(U32.to_nat(l), d, labels, hlabs))

def u.fn_make.end(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, d: Nat, labels: List<&2, Wa.Wasm.Label>,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  el: {List.length(&2, U32, locals) == 6n : Nat}, hc: u.CallersInv(ts, funcs, callers, 1n), hlabs: u.FnMakeLabs(d, labels)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(labels, 1n, stack, locals, mem)):
  match d labels:
    case 0n Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(Nil{}, 1n, stack, locals, mem)), hlabs)
    case 0n Con{Wa.Wasm.Label{_, _, af, _}, Nil{}}:
      (_, p1) = hlabs
      (_, eaf) = p1
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{_, Nil{}, 1n, stack, locals}, callers})
      Inl{(Unit{}, (Unit{}, u.callers.to_stack0(ts, funcs, callers, 1n, hc)))}
    case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(labels, 1n, stack, locals, mem)), hlabs)
    case 1n+_ Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(Nil{}, 1n, stack, locals, mem)), hlabs)
    case 1n+p Con{Wa.Wasm.Label{_, _, af, _}, outer}:
      (_, p1) = hlabs
      (haf, ho) = p1
      u.fn_make.mk(ts, funcs, af, outer, stack, locals, callers, p, el, hc, haf, ho)

def u.fn_make.step_inv(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, +d: Nat,
  +el: {List.length(&2, U32, locals) == 6n : Nat}, hc: u.CallersInv(M.mod.with.ts(funcs), funcs, callers, 1n),
  hcode: u.FnMakeCode(code, d), hlabs: u.FnMakeLabs(d, labels)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Wa.Wasm.Frame{code, labels, 1n, stack, locals}, mem)):
  match code:
    case Nil{}: u.fn_make.end(M.mod.with.ts(funcs), funcs, d, labels, stack, locals, callers, mem, el, hc, hlabs)
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+v}: u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{v, stack}, locals, callers, d, el, hc, hcode, hlabs)
        case Wa.Wasm.Instr.local_get{+i}: u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{Maybe.default(&2, U32, List.get(&2, U32, locals, U32.to_nat(i)), 0), stack}, locals, callers, d, el, hc, hcode, hlabs)
        case Wa.Wasm.Instr.memory_size{}:
          match mem:
            case Wa.Wasm.Memory{p, _, _, _}: u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{p, stack}, locals, callers, d, el, hc, hcode, hlabs)
        case Wa.Wasm.Instr.local_set{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}:
              u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, s, List.set(&2, U32, locals, U32.to_nat(i), v), callers, d,
                Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), 6n,
                  u.len.set(locals, U32.to_nat(i), v), el), hc, hcode, hlabs)
        case Wa.Wasm.Instr.local_tee{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}:
              u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{v, s}, List.set(&2, U32, locals, U32.to_nat(i), v), callers, d,
                Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), 6n,
                  u.len.set(locals, U32.to_nat(i), v), el), hc, hcode, hlabs)
        case Wa.Wasm.Instr.op{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+b, Con{+a, +s}}: u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{Wa.Wasm.op(o, a, b), s}, locals, callers, d, el, hc, hcode, hlabs)
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}: u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{Bool.to_u32(U32.is_zero(a)), s}, locals, callers, d, el, hc, hcode, hlabs)
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), M.mod.with.ts(funcs), funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{v, s}, locals, callers, d, el, hc, hcode, hlabs))
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), M.mod.with.ts(funcs), funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, v => u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, Con{v, s}, locals, callers, d, el, hc, hcode, hlabs))
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, M.mod.with.ts(funcs), funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, s, locals, callers, d, el, hc, hcode, hlabs))
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, M.mod.with.ts(funcs), funcs, callers, rest, labels, 1n, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes}, u.fn_make.mk(M.mod.with.ts(funcs), funcs, rest, labels, s, locals, callers, d, el, hc, hcode, hlabs))
        case Wa.Wasm.Instr.memory_grow{}:
          Empty.absurd(u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.grow(rest, labels, 1n, stack, locals, mem)), hcode)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          Empty.absurd(u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.block(Wa.Wasm.blocktype(M.mod.with.ts(funcs), bt), Some{body}, body, rest, labels, 1n, stack, locals, mem)), hcode)
        case Wa.Wasm.Instr.block{+bt, +body}:
          (ebt, p1) = hcode
          (hb, hr) = p1
          %Equal.sym(Wa.Wasm.Blocktype, bt, Wa.Wasm.Blocktype.empty{}, ebt) :
            u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.block(Wa.Wasm.blocktype(M.mod.with.ts(funcs), _), None{}, body, rest, labels, 1n, stack, locals, mem))
          u.fn_make.mk(M.mod.with.ts(funcs), funcs, body, Con{Wa.Wasm.Label{0n, None{}, rest, Nat.sub(List.length(&2, U32, stack), 0n)}, labels}, stack, locals, callers, 1n+d, el, hc, hb, ({==}, (hr, hlabs)))
        case Wa.Wasm.Instr.br{+l}:
          u.fn_make.br(M.mod.with.ts(funcs), funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), stack, locals, callers, mem, el, hc,
            u.fn_make.drop(U32.to_nat(l), d, labels, hlabs))
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+c, +s}: u.fn_make.br_if(M.mod.with.ts(funcs), funcs, U32.is_zero(c), l, rest, labels, s, locals, callers, mem, d, el, hc, hcode, hlabs)
        case Wa.Wasm.Instr.br_table{+ls, +def_l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+i, +s}:
              +t = Wa.Wasm.br_table.target(ls, i, def_l)
              u.fn_make.br(M.mod.with.ts(funcs), funcs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(t)), s, locals, callers, mem, el, hc,
                u.fn_make.drop(U32.to_nat(t), d, labels, hlabs))
        case Wa.Wasm.Instr.call{+idx}:
          (e2, p1) = hcode
          (ed1, erest) = p1
          +hl1 = {(%ed1 : u.FnMakeLabs(_, labels); hlabs) : u.FnMakeLabs(1n, labels)}
          %Equal.sym(U32, idx, 2, e2) :
            u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), _), rest, labels, 1n, stack, locals, mem))
          Inr{(0n, Inr{Inr{Inr{Inr{({==}, (Inl{({==}, ({==}, (el, (erest, (hl1, hc)))))}, Inl{({==}, {==})}))}}}})}

# BodyFrame (run or fallible helper) step preservation
# Bundled caller info for a BodyFrame: either run (oom=[], callers=[]) or fallible helper (oom=0<>orest, CallersInv)
def u.BodyCallers(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, oom: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>) -> Data:
  match oom:
    case Nil{}: {callers == Nil{} : List<&2, Wa.Wasm.Frame>}
    case Con{_, rest}: u.CallersInv(ts, funcs, callers, 1n+List.length(&2, U32, rest))

def u.body.to_fallible.nil(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +res: Nat, +regs: Nat, +h: Nat, +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  e8: {base == 8 : U32}, e8n: {baseN == 8n : Nat}, er1: {res == 1n : Nat},
  hb: u.BodyFrame(ts, funcs, base, baseN, Nil{}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}),
  hbc: {callers == Nil{} : List<&2, Wa.Wasm.Frame>}) ->
  u.FallibleStack(ts, funcs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}, callers):
  +h1 = {(%e8 : u.BodyFrame(ts, funcs, _, baseN, Nil{}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); hb) :
          u.BodyFrame(ts, funcs, 8, baseN, Nil{}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  +h2 = {(%e8n : u.BodyFrame(ts, funcs, 8, _, Nil{}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); h1) :
          u.BodyFrame(ts, funcs, 8, 8n, Nil{}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  +hb8 = {(%er1 : u.BodyFrame(ts, funcs, 8, 8n, Nil{}, _, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); h2) :
          u.BodyFrame(ts, funcs, 8, 8n, Nil{}, 1n, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  Inr{Inl{(regs, (hbc, hb8))}}

def u.body.to_fallible.con(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +v0: U32, +orest: List<&2, U32>, +res: Nat, +regs: Nat, +h: Nat,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  ev0: {v0 == 0 : U32}, e0: {base == 0 : U32}, e0n: {baseN == 0n : Nat}, er: {res == 1n+List.length(&2, U32, orest) : Nat},
  hb: u.BodyFrame(ts, funcs, base, baseN, Con{v0, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}),
  hbc: u.CallersInv(ts, funcs, callers, 1n+List.length(&2, U32, orest))) ->
  u.FallibleStack(ts, funcs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}, callers):
  +h1 = {(%ev0 : u.BodyFrame(ts, funcs, base, baseN, Con{_, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); hb) :
          u.BodyFrame(ts, funcs, base, baseN, Con{0, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  +h2 = {(%e0 : u.BodyFrame(ts, funcs, _, baseN, Con{0, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); h1) :
          u.BodyFrame(ts, funcs, 0, baseN, Con{0, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  +h3 = {(%e0n : u.BodyFrame(ts, funcs, 0, _, Con{0, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); h2) :
          u.BodyFrame(ts, funcs, 0, 0n, Con{0, orest}, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  +hb0 = {(%er : u.BodyFrame(ts, funcs, 0, 0n, Con{0, orest}, _, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}); h3) :
          u.BodyFrame(ts, funcs, 0, 0n, Con{0, orest}, 1n+List.length(&2, U32, orest), regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals})}
  Inr{Inr{Inl{(orest, (regs, (hb0, hbc)))}}}

def u.body.to_fallible(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  oom: List<&2, U32>, +res: Nat, +regs: Nat, +h: Nat, fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>,
  +hb: u.BodyFrame(ts, funcs, base, baseN, oom, res, regs, h, fr),
  hbc: u.BodyCallers(ts, funcs, oom, callers)) -> u.FallibleStack(ts, funcs, h, fr, callers):
  match oom:
    case Nil{}:
      match fr:
        case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
          (bk, _) = hb
          (e8, b1a) = bk
          (e8n, er1) = b1a
          u.body.to_fallible.nil(ts, funcs, base, baseN, res, regs, h, code, labels, results, stack, locals, callers, e8, e8n, er1, hb, hbc)
    case Con{+v0, +orest}:
      match fr:
        case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
          (bk, _) = hb
          (ev0, bk1) = bk
          (e0, bk2) = bk1
          (e0n, bk3) = bk2
          (er, _) = bk3
          u.body.to_fallible.con(ts, funcs, base, baseN, v0, orest, res, regs, h, code, labels, results, stack, locals, callers, ev0, e0, e0n, er, hb, hbc)

def u.body.mk(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +oom: List<&2, U32>, +res: Nat, +regs: Nat, +d: Nat, +h: Nat,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hle: N.Le(h, List.length(&2, U32, stack)), hcok: u.CodeOk(funcs, base, baseN, oom, regs, code, d, h),
  hlabs: u.InLabs(funcs, base, baseN, oom, regs, d, labels), hbc: u.BodyCallers(ts, funcs, oom, callers)) ->
  u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, callers}):
  Inr{(h, u.body.to_fallible(ts, funcs, base, baseN, oom, res, regs, h, Wa.Wasm.Frame{code, labels, results, stack, locals}, callers,
    (bk, (er, (el, (hle, Inl{(d, (hcok, hlabs))})))), hbc))}

def u.body.outer_exit(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, oom: List<&2, U32>,
  +af: List<&2, Wa.Wasm.Instr>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +n: Nat, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, ho: u.OuterLab(oom, n, lp, af), hbc: u.BodyCallers(ts, funcs, oom, callers)) ->
  u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{af, Nil{}, results, stack, locals}, callers}):
  match oom:
    case Nil{}:
      (_, p1) = ho
      (_, eaf) = p1
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, [Wa.Wasm.Instr.local_get{2}], eaf) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{_, Nil{}, results, stack, locals}, callers})
      %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, hbc) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{[Wa.Wasm.Instr.local_get{2}], Nil{}, results, stack, locals}, _})
      Inl{(Unit{}, (Unit{}, Unit{}))}
    case Con{_, rest}:
      (_, p1) = ho
      (_, eaf) = p1
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) :
        u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{_, Nil{}, results, stack, locals}, callers})
      Inl{(Unit{}, (Unit{}, u.callers.to_stack0(ts, funcs, callers, 1n+List.length(&2, U32, rest), hbc)))}

def u.body.done(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, oom: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +rs: List<&2, U32>, +mem: Wa.Wasm.Memory, hbc: u.BodyCallers(ts, funcs, oom, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.Step.done{rs, mem}):
  match oom:
    case Nil{}:
      %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, hbc) : u.StepPres(ts, funcs, _, Wa.Wasm.Step.done{rs, mem})
      Unit{}
    case Con{_, rest}:
      u.done.from_callers(ts, funcs, callers, rs, mem, 1n+List.length(&2, U32, rest), hbc)

def u.inlabs.drop(+funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat, +oom: List<&2, U32>, +regs: Nat,
  n: Nat, d: Nat, ls: List<&2, Wa.Wasm.Label>, hlabs: u.InLabs(funcs, base, baseN, oom, regs, d, ls)) ->
  S.OR({List.drop(&2, Wa.Wasm.Label, ls, n) == Nil{} : List<&2, Wa.Wasm.Label>},
    S.EX(d2 => u.InLabs(funcs, base, baseN, oom, regs, d2, List.drop(&2, Wa.Wasm.Label, ls, n)))):
  match n:
    case 0n:
      match ls:
        case Nil{}: Inl{{==}}
        case Con{_, _}: Inr{(d, hlabs)}
    case 1n+q:
      match d ls:
        case 0n Nil{}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.InLabs(funcs, base, baseN, oom, regs, d2, List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q)))), hlabs)
        case 0n Con{Wa.Wasm.Label{_, _, _, _}, Nil{}}: Inl{u.drop.nil(Wa.Wasm.Label, q)}
        case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, ls, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.InLabs(funcs, base, baseN, oom, regs, d2, List.drop(&2, Wa.Wasm.Label, ls, 1n+q)))), hlabs)
        case 1n+_ Nil{}: Empty.absurd(S.OR({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q) == Nil{} : List<&2, Wa.Wasm.Label>},
          S.EX(d2 => u.InLabs(funcs, base, baseN, oom, regs, d2, List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+q)))), hlabs)
        case 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
          (_, h1) = hlabs
          (_, ho) = h1
          u.inlabs.drop(funcs, base, baseN, oom, regs, q, p, outer, ho)

def u.outer.lp(oom: List<&2, U32>, +n: Nat, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +af: List<&2, Wa.Wasm.Instr>,
  ho: u.OuterLab(oom, n, lp, af)) -> {lp == None{} : Maybe<&2, List<&2, Wa.Wasm.Instr>>}:
  match oom:
    case Nil{}:
      (_, p1) = ho
      (elp, _) = p1
      elp
    case Con{_, _}:
      (_, p1) = ho
      (elp, _) = p1
      elp

def u.body.br.in(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +oom: List<&2, U32>, +res: Nat, +regs: Nat, d2: Nat, ls: List<&2, Wa.Wasm.Label>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hbc: u.BodyCallers(ts, funcs, oom, callers), +hl: u.InLabs(funcs, base, baseN, oom, regs, d2, ls)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, results, stack, locals, mem)):
  match d2 ls:
    case 0n Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(Nil{}, results, stack, locals, mem)), hl)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
      +elp = u.outer.lp(oom, n, lp, af, hl)
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) :
        u.StepPres(ts, funcs, callers, Wa.Wasm.step.br.to(n, _, af, hh, Nil{}, results,
          List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh))), locals, mem))
      u.body.outer_exit(ts, funcs, oom, af, results,
        List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh))),
        locals, callers, n, lp, hl, hbc)
    case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, results, stack, locals, mem)), hl)
    case 1n+_ Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(Nil{}, results, stack, locals, mem)), hl)
    case 1n+p Con{Wa.Wasm.Label{+n, lp, +af, +hh}, +outer}:
      match lp:
        case None{}:
          (haf, h1) = hl
          (_, ho) = h1
          +kept = List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
          u.body.mk(ts, funcs, base, baseN, oom, res, regs, p, 0n, af, outer, results, kept, locals, callers, bk, er, el, N.le_zero(List.length(&2, U32, kept)), haf, ho, hbc)
        case Some{+body}:
          (haf, h1) = hl
          (+hlp1, ho) = h1
          +kept = List.append(&2, U32, List.take(&2, U32, stack, n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
          u.body.mk(ts, funcs, base, baseN, oom, res, regs, 1n+p, 0n, body, Con{Wa.Wasm.Label{n, Some{body}, af, hh}, outer},
            results, kept, locals, callers, bk, er, el, N.le_zero(List.length(&2, U32, kept)), hlp1, (haf, (hlp1, ho)), hbc)

def u.body.br(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +oom: List<&2, U32>, +res: Nat, +regs: Nat, +ls: List<&2, Wa.Wasm.Label>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hbc: u.BodyCallers(ts, funcs, oom, callers),
  hd: S.OR({ls == Nil{} : List<&2, Wa.Wasm.Label>}, S.EX(d2 => u.InLabs(funcs, base, baseN, oom, regs, d2, ls)))) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(ls, results, stack, locals, mem)):
  match hd:
    case Inl{enil}:
      %Equal.sym(List<&2, Wa.Wasm.Label>, ls, Nil{}, enil) : u.StepPres(ts, funcs, callers, Wa.Wasm.step.br(_, results, stack, locals, mem))
      u.body.done(ts, funcs, oom, callers, Wa.Wasm.results(stack, results), mem, hbc)
    case Inr{r}:
      (d2, hl) = r
      u.body.br.in(ts, funcs, base, baseN, oom, res, regs, d2, ls, results, stack, locals, callers, mem, bk, er, el, hbc, hl)

def u.body.br_if(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +oom: List<&2, U32>, +res: Nat, +regs: Nat, +d: Nat, +h: Nat, z: Bool, +l: U32,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hle: N.Le(h, 1n+List.length(&2, U32, s)), hcok: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, Nat.sub(h, 1n)),
  hlabs: u.InLabs(funcs, base, baseN, oom, regs, d, labels), hbc: u.BodyCallers(ts, funcs, oom, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.br_if.if(z, l, rest, labels, results, s, locals, mem)):
  match z:
    case True{}: u.body.mk(ts, funcs, base, baseN, oom, res, regs, d, Nat.sub(h, 1n), rest, labels, results, s, locals, callers, bk, er, el, u.le.sub1(h, List.length(&2, U32, s), hle), hcok, hlabs, hbc)
    case False{}: u.body.br(ts, funcs, base, baseN, oom, res, regs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, callers, mem,
      bk, er, el, hbc, u.inlabs.drop(funcs, base, baseN, oom, regs, U32.to_nat(l), d, labels, hlabs))

def u.body.end(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +oom: List<&2, U32>, +res: Nat, +regs: Nat, d: Nat, labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hlabs: u.InLabs(funcs, base, baseN, oom, regs, d, labels), hbc: u.BodyCallers(ts, funcs, oom, callers)) ->
  u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(labels, results, stack, locals, mem)):
  match d labels:
    case 0n Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(Nil{}, results, stack, locals, mem)), hlabs)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, _}, Nil{}}:
      u.body.outer_exit(ts, funcs, oom, af, results, stack, locals, callers, n, lp, hlabs, hbc)
    case 0n Con{Wa.Wasm.Label{_, _, _, _}, Con{_, _}}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(labels, results, stack, locals, mem)), hlabs)
    case 1n+_ Nil{}: Empty.absurd(u.StepPres(ts, funcs, callers, Wa.Wasm.step.end(Nil{}, results, stack, locals, mem)), hlabs)
    case 1n+p Con{Wa.Wasm.Label{_, _, +af, _}, +outer}:
      (haf, h1) = hlabs
      (_, ho) = h1
      u.body.mk(ts, funcs, base, baseN, oom, res, regs, p, 0n, af, outer, results, stack, locals, callers, bk, er, el, N.le_zero(List.length(&2, U32, stack)), haf, ho, hbc)

def u.body.to_caller.nil(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +res: Nat, +regs: Nat, +d: Nat, +q: Nat,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s2: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  +e8: {base == 8 : U32}, +e8n: {baseN == 8n : Nat}, er1: {res == 1n : Nat},
  er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hq60: N.Le(q, 60n), hoomc: u.OomCont(base, baseN, Nil{}, d, regs, q, rest),
  hrest: u.CodeOk(funcs, base, baseN, Nil{}, regs, rest, d, 0n), hlabs: u.InLabs(funcs, base, baseN, Nil{}, regs, d, labels),
  hbc: {callers == Nil{} : List<&2, Wa.Wasm.Frame>}) ->
  u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q):
  +el8 = {(%e8n : {List.length(&2, U32, locals) == Nat.add(_, regs) : Nat}; el) : {List.length(&2, U32, locals) == 8n+regs : Nat}}
  +er1a = Equal.trans(Nat, results, res, 1n, er, er1)
  +ho1 = {(%e8 : u.OomCont(_, baseN, Nil{}, d, regs, q, rest); hoomc) : u.OomCont(8, baseN, Nil{}, d, regs, q, rest)}
  +hoom8 = {(%e8n : u.OomCont(8, _, Nil{}, d, regs, q, rest); ho1) : u.OomCont(8, 8n, Nil{}, d, regs, q, rest)}
  +hr1 = {(%e8 : u.CodeOk(funcs, _, baseN, Nil{}, regs, rest, d, 0n); hrest) : u.CodeOk(funcs, 8, baseN, Nil{}, regs, rest, d, 0n)}
  +hr8 = {(%e8n : u.CodeOk(funcs, 8, _, Nil{}, regs, rest, d, 0n); hr1) : u.CodeOk(funcs, 8, 8n, Nil{}, regs, rest, d, 0n)}
  +hl1 = {(%e8 : u.InLabs(funcs, _, baseN, Nil{}, regs, d, labels); hlabs) : u.InLabs(funcs, 8, baseN, Nil{}, regs, d, labels)}
  +hl8 = {(%e8n : u.InLabs(funcs, 8, _, Nil{}, regs, d, labels); hl1) : u.InLabs(funcs, 8, 8n, Nil{}, regs, d, labels)}
  Inr{Inl{(regs, (d, (hbc, (({==}, ({==}, {==})), (er1a, (el8, (hq60, (hoom8, (hr8, hl8)))))))))}}

def u.body.to_caller.con(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  +v0: U32, +orest: List<&2, U32>, +res: Nat, +regs: Nat, +d: Nat, +q: Nat,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s2: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  +ev0: {v0 == 0 : U32}, +e0: {base == 0 : U32}, +e0n: {baseN == 0n : Nat}, +er_o: {res == 1n+List.length(&2, U32, orest) : Nat}, hle_o: N.Le(res, 60n),
  er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hq60: N.Le(q, 60n), hoomc: u.OomCont(base, baseN, Con{v0, orest}, d, regs, q, rest),
  hrest: u.CodeOk(funcs, base, baseN, Con{v0, orest}, regs, rest, d, 0n), hlabs: u.InLabs(funcs, base, baseN, Con{v0, orest}, regs, d, labels),
  hbc: u.CallersInv(ts, funcs, callers, 1n+List.length(&2, U32, orest))) ->
  u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q):
  +el0 = {(%e0n : {List.length(&2, U32, locals) == Nat.add(_, regs) : Nat}; el) : {List.length(&2, U32, locals) == regs : Nat}}
  +ero = Equal.trans(Nat, results, res, 1n+List.length(&2, U32, orest), er, er_o)
  +hle0 = {(%er_o : N.Le(_, 60n); hle_o) : N.Le(1n+List.length(&2, U32, orest), 60n)}
  +ho1 = {(%ev0 : u.OomCont(base, baseN, Con{_, orest}, d, regs, q, rest); hoomc) : u.OomCont(base, baseN, Con{0, orest}, d, regs, q, rest)}
  +ho2 = {(%e0 : u.OomCont(_, baseN, Con{0, orest}, d, regs, q, rest); ho1) : u.OomCont(0, baseN, Con{0, orest}, d, regs, q, rest)}
  +hoom0 = {(%e0n : u.OomCont(0, _, Con{0, orest}, d, regs, q, rest); ho2) : u.OomCont(0, 0n, Con{0, orest}, d, regs, q, rest)}
  +hr1 = {(%ev0 : u.CodeOk(funcs, base, baseN, Con{_, orest}, regs, rest, d, 0n); hrest) : u.CodeOk(funcs, base, baseN, Con{0, orest}, regs, rest, d, 0n)}
  +hr2 = {(%e0 : u.CodeOk(funcs, _, baseN, Con{0, orest}, regs, rest, d, 0n); hr1) : u.CodeOk(funcs, 0, baseN, Con{0, orest}, regs, rest, d, 0n)}
  +hr0 = {(%e0n : u.CodeOk(funcs, 0, _, Con{0, orest}, regs, rest, d, 0n); hr2) : u.CodeOk(funcs, 0, 0n, Con{0, orest}, regs, rest, d, 0n)}
  +hl1 = {(%ev0 : u.InLabs(funcs, base, baseN, Con{_, orest}, regs, d, labels); hlabs) : u.InLabs(funcs, base, baseN, Con{0, orest}, regs, d, labels)}
  +hl2 = {(%e0 : u.InLabs(funcs, _, baseN, Con{0, orest}, regs, d, labels); hl1) : u.InLabs(funcs, 0, baseN, Con{0, orest}, regs, d, labels)}
  +hl0 = {(%e0n : u.InLabs(funcs, 0, _, Con{0, orest}, regs, d, labels); hl2) : u.InLabs(funcs, 0, 0n, Con{0, orest}, regs, d, labels)}
  Inr{Inr{(orest, (regs, (d, (({==}, ({==}, ({==}, ({==}, hle0)))), (ero, (el0, (hq60, (hoom0, (hr0, (hl0, hbc))))))))))}}

def u.body.to_caller(+ts: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Cr.Cir.Func>, +base: U32, +baseN: Nat,
  oom: List<&2, U32>, +res: Nat, +regs: Nat, +d: Nat, +q: Nat,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s2: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>,
  bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hq60: N.Le(q, 60n), hoomc: u.OomCont(base, baseN, oom, d, regs, q, rest),
  hrest: u.CodeOk(funcs, base, baseN, oom, regs, rest, d, 0n), hlabs: u.InLabs(funcs, base, baseN, oom, regs, d, labels),
  hbc: u.BodyCallers(ts, funcs, oom, callers)) ->
  u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q):
  match oom:
    case Nil{}:
      (e8, b1) = bk
      (e8n, er1) = b1
      u.body.to_caller.nil(ts, funcs, base, baseN, res, regs, d, q, rest, labels, results, s2, locals, callers, e8, e8n, er1, er, el, hq60, hoomc, hrest, hlabs, hbc)
    case Con{+v0, +orest}:
      (ev0, b1) = bk
      (e0, b2) = b1
      (e0n, b3) = b2
      (er_o, hle_o) = b3
      u.body.to_caller.con(ts, funcs, base, baseN, v0, orest, res, regs, d, q, rest, labels, results, s2, locals, callers, ev0, e0, e0n, er_o, hle_o, er, el, hq60, hoomc, hrest, hlabs, hbc)

def u.locals.len(+stack: List<&2, U32>, +p: Nat, +fregs: Nat, hp: N.Le(p, List.length(&2, U32, stack)), hpr: N.Le(p, fregs)) ->
  {List.length(&2, U32, List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p)), List.replicate(U32, Nat.sub(fregs, p), 0))) == fregs : Nat}:
  +la = Equal.trans(Nat, List.length(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p))),
    List.length(&2, U32, List.take(&2, U32, stack, p)), p, u.len.rev(U32, List.take(&2, U32, stack, p)), u.len.take(U32, stack, p, hp))
  +lb = u.len.rep(U32, Nat.sub(fregs, p), 0)
  Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p)), List.replicate(U32, Nat.sub(fregs, p), 0))),
    Nat.add(List.length(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p))), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))), fregs,
    u.len.app(U32, List.reverse(&2, U32, List.take(&2, U32, stack, p)), List.replicate(U32, Nat.sub(fregs, p), 0)),
    Equal.trans(Nat, Nat.add(List.length(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p))), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))),
      Nat.add(p, Nat.sub(fregs, p)), fregs,
      Equal.trans(Nat, Nat.add(List.length(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p))), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))),
        Nat.add(p, List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))), Nat.add(p, Nat.sub(fregs, p)),
        Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0))),
          List.length(&2, U32, List.reverse(&2, U32, List.take(&2, U32, stack, p))), p, la),
        Equal.cong(Nat, Nat, z => Nat.add(p, z), List.length(&2, U32, List.replicate(U32, Nat.sub(fregs, p), 0)), Nat.sub(fregs, p), lb)),
      u.le.add(p, fregs, hpr)))

def u.fallible.call2(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +idx: U32, +q: Nat, e2: {idx == 2 : U32}, +eq1: {q == 1n : Nat},
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hcaller: @s2: List<&2, U32> -> N.Le(q, 60n) -> u.CallersInv(M.mod.with.ts(funcs), funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), idx), rest, labels, results, stack, locals, mem)):
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  %Equal.sym(U32, idx, 2, e2) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, _), rest, labels, results, stack, locals, mem))
  +hc1 = {(%eq1 : u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, List.drop(&2, U32, stack, 0n), locals}, callers}, _);
    hcaller(List.drop(&2, U32, stack, 0n), (%Equal.sym(Nat, q, 1n, eq1) : N.Le(_, 60n); Unit{}))) :
    u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, List.drop(&2, U32, stack, 0n), locals}, callers}, 1n)}
  Inr{(0n, Inr{Inr{Inr{Inr{({==}, (hc1, Inl{({==}, {==})}))}}}})}

def u.fallible.call3(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +idx: U32, +h: Nat, +q: Nat, e3: {idx == 3 : U32}, +eq1: {q == 1n : Nat},
  h4: N.Le(4n, h),
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, hle: N.Le(h, List.length(&2, U32, stack)),
  hcaller: @s2: List<&2, U32> -> N.Le(q, 60n) -> u.CallersInv(M.mod.with.ts(funcs), funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), idx), rest, labels, results, stack, locals, mem)):
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  %Equal.sym(U32, idx, 3, e3) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, _), rest, labels, results, stack, locals, mem))
  +hc1 = {(%eq1 : u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, List.drop(&2, U32, stack, 4n), locals}, callers}, _);
    hcaller(List.drop(&2, U32, stack, 4n), (%Equal.sym(Nat, q, 1n, eq1) : N.Le(_, 60n); Unit{}))) :
    u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, List.drop(&2, U32, stack, 4n), locals}, callers}, 1n)}
  +el6 = u.locals.len(stack, 4n, 6n, N.le_trans(4n, h, List.length(&2, U32, stack), h4, hle), Unit{})
  Inr{(0n, Inr{Inr{Inr{Inl{({==}, (el6, (hc1, Inl{({==}, {==})})))}}}})}

def u.fallible.callfn(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), +idx: U32, +h: Nat, +q: Nat,
  +fn: U32, +p: Nat, +fregs: Nat, +fbody: Cr.Cir.Stmt, +fret: List<&2, Cr.Cir.Expr>, +forest: List<&2, U32>,
  eidx: {idx == U32.add(5, fn) : U32},
  +ef: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, fregs, fbody, fret, Con{0, forest}}} : Maybe<&2, Cr.Cir.Func>},
  +eqf: {1n+List.length(&2, U32, forest) == q : Nat}, +heqr: {List.length(&2, Cr.Cir.Expr, fret) == q : Nat},
  hph: N.Le(p, h), +hq60: N.Le(q, 60n),
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, hle: N.Le(h, List.length(&2, U32, stack)),
  hcaller: @s2: List<&2, U32> -> N.Le(q, 60n) -> u.CallersInv(M.mod.with.ts(funcs), funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), idx), rest, labels, results, stack, locals, mem)):
  +hokf = u.mok.hokf(prog, regs, funcs, M, MD, B, mok)
  +hooms = u.mok.hooms(prog, regs, funcs, M, MD, B, mok)
  +hfle = u.mok.hfle(prog, regs, funcs, M, MD, B, mok)
  +hft = u.mok.hft(prog, regs, funcs, M, MD, B, mok)
  +hBMD = u.mok.hBMD(prog, regs, funcs, M, MD, B, mok)
  +hN = u.mok.hN(prog, regs, funcs, M, MD, B, mok)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +f = {Cr.Cir.Func{p, fregs, fbody, fret, Con{0, forest}} : Cr.Cir.Func}
  +ti = U32.from_nat(5n+U32.to_nat(fn))
  +bti = U32.from_nat(Nat.add(5n+List.length(&2, Cr.Cir.Func, funcs), U32.to_nat(fn)))
  +efat = u.fs.at.fn(prog, regs, funcs, k, fn, M, f, ef, hft)
  +etat = V.ts.at.fn(funcs, U32.to_nat(fn), M, p, fregs, fbody, fret, Con{0, forest}, ef, hft)
  +ebt = u.blocktype.fn(funcs, U32.to_nat(fn), M, p, fregs, fbody, fret, Con{0, forest}, ef, hft, List.length(&2, Cr.Cir.Expr, fret), {==})
  +hok1 = u.get.ok.func(funcs, funcs, U32.to_nat(fn), f, hokf, ef)
  +hpr = N.toLe(p, fregs, u.and.l(Nat.is_le(p, fregs), V.ok.oom(Con{0, forest}, List.length(&2, Cr.Cir.Expr, fret)) && (V.ok.exprs(True{}, fret, fregs) && V.ok.stmt.go(True{}, True{}, funcs, fbody, fregs, 0n)), hok1))
  +h1 = u.and.r(Nat.is_le(p, fregs), V.ok.oom(Con{0, forest}, List.length(&2, Cr.Cir.Expr, fret)) && (V.ok.exprs(True{}, fret, fregs) && V.ok.stmt.go(True{}, True{}, funcs, fbody, fregs, 0n)), hok1)
  +h2 = u.and.r(V.ok.oom(Con{0, forest}, List.length(&2, Cr.Cir.Expr, fret)), V.ok.exprs(True{}, fret, fregs) && V.ok.stmt.go(True{}, True{}, funcs, fbody, fregs, 0n), h1)
  +hokb = u.and.r(V.ok.exprs(True{}, fret, fregs), V.ok.stmt.go(True{}, True{}, funcs, fbody, fregs, 0n), h2)
  +hM = u.get.fregs.le(funcs, M, U32.to_nat(fn), p, fregs, fbody, fret, Con{0, forest}, hfle, ef)
  +hns = N.le_trans(4n+CS.NS(fbody), 4n+B, U32.to_nat(MD),
    u.get.ns.le(funcs, B, U32.to_nat(fn), p, fregs, fbody, fret, Con{0, forest},
      N.le_trans(CS.NFs(funcs), Nat.add(CS.NS(prog), CS.NFs(funcs)), B, N.le_add_l(CS.NS(prog), CS.NFs(funcs)), hN), ef),
    hBMD)
  +hcok = u.stmt.code_ok(funcs, True{}, 0, 0n, Con{0, forest}, fregs, fbody, 0n, Cr.Cir.code.exprs(0, fret, Nil{}), M, MD,
    Inr{({==}, ({==}, {==}))}, hokf, hooms, hM, hns, hokb,
    u.exprs.code_ok(funcs, 0, 0n, Con{0, forest}, fregs, fret, Nil{}, 0n, 0n, Unit{}))
  +elf = u.locals.len(stack, p, fregs, N.le_trans(p, h, List.length(&2, U32, stack), hph, hle), hpr)
  +eqro = Equal.trans(Nat, List.length(&2, Cr.Cir.Expr, fret), q, 1n+List.length(&2, U32, forest), heqr, Equal.sym(Nat, 1n+List.length(&2, U32, forest), q, eqf))
  +h60o = {(%Equal.sym(Nat, 1n+List.length(&2, U32, forest), q, eqf) : N.Le(_, 60n); hq60) : N.Le(1n+List.length(&2, U32, forest), 60n)}
  +hc = {(%Equal.sym(Nat, 1n+List.length(&2, U32, forest), q, eqf) :
    u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, List.drop(&2, U32, stack, p), locals}, callers}, _);
    hcaller(List.drop(&2, U32, stack, p), hq60)) :
    u.CallersInv(ts, funcs, Con{Wa.Wasm.Frame{rest, labels, results, List.drop(&2, U32, stack, p), locals}, callers}, 1n+List.length(&2, U32, forest))}
  +ebt2 = Equal.trans(Maybe<&2, Wa.Wasm.Type>,
    Wa.Wasm.blocktype(ts, Cr.Cir.func.blocktype(List.length(&2, Cr.Cir.Expr, fret), bti)),
    Some{Wa.Wasm.Type{0n, List.length(&2, Cr.Cir.Expr, fret)}},
    Some{Wa.Wasm.Type{0n, 1n+List.length(&2, U32, forest)}}, ebt,
    Equal.cong(Nat, Maybe<&2, Wa.Wasm.Type>, z => Some{Wa.Wasm.Type{0n, z}}, List.length(&2, Cr.Cir.Expr, fret), 1n+List.length(&2, U32, forest), eqro))
  %Equal.sym(U32, idx, U32.add(5, fn), eidx) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, Wa.Wasm.func.at(fs, _), rest, labels, results, stack, locals, mem))
  %Equal.sym(Maybe<&2, Wa.Wasm.Func>, Wa.Wasm.func.at(fs, U32.add(5, fn)), Some{Cr.Cir.func.compile(f, ti, bti)}, efat) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call(ts, _, rest, labels, results, stack, locals, mem))
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.type.at(ts, ti), Some{Wa.Wasm.Type{p, List.length(&2, Cr.Cir.Expr, fret)}}, etat) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.call.of(_, Nat.sub(fregs, p), M.body(Cr.Cir.func.compile(f, ti, bti)), rest, labels, results, stack, locals, mem))
  +bt_f = Cr.Cir.func.blocktype(List.length(&2, Cr.Cir.Expr, fret), bti)
  +bd_f = Cr.Cir.code.stmt(0, Con{0, forest}, fbody, 0n, Cr.Cir.code.exprs(0, fret, Nil{}))
  +bk_f = {({==}, ({==}, ({==}, ({==}, h60o)))) : u.BodyKind(0, 0n, Con{0, forest}, 1n+List.length(&2, U32, forest))}
  +hb4_f = {Inr{(bt_f, (bd_f, ({==}, ({==}, (ebt2, ((forest, {==}), hcok))))))} :
    S.OR(S.EX(d => S.P2(u.CodeOk(funcs, 0, 0n, Con{0, forest}, fregs, M.body(Cr.Cir.func.compile(f, ti, bti)), d, 0n),
        u.InLabs(funcs, 0, 0n, Con{0, forest}, fregs, d, Nil{}))),
      Sigma<&2, &2, Wa.Wasm.Blocktype, bt => Sigma<&2, &2, List<&2, Wa.Wasm.Instr>, body =>
        S.P2({Nil{} == Nil{} : List<&2, Wa.Wasm.Label>},
        S.P2({M.body(Cr.Cir.func.compile(f, ti, bti)) == [Wa.Wasm.Instr.block{bt, body}] : List<&2, Wa.Wasm.Instr>},
        S.P2({Wa.Wasm.blocktype(ts, bt) == Some{Wa.Wasm.Type{0n, 1n+List.length(&2, U32, forest)}} : Maybe<&2, Wa.Wasm.Type>},
        S.P2(Sigma<&2, &2, List<&2, U32>, orest => {Con{0, forest} == Con{0, orest} : List<&2, U32>}>,
          u.CodeOk(funcs, 0, 0n, Con{0, forest}, fregs, body, 0n, 0n)))))>>)}
  Inr{(0n, Inr{Inr{Inl{(forest, (fregs, ((bk_f, (eqro, (elf, (Unit{}, hb4_f)))), hc)))}}})}

def u.fallible.step_call(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), +idx: U32, +h: Nat, +q: Nat,
  htgt: u.FallibleTarget(funcs, h, idx, q),
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, +hle: N.Le(h, List.length(&2, U32, stack)),
  hcaller: @s2: List<&2, U32> -> N.Le(q, 60n) -> u.CallersInv(M.mod.with.ts(funcs), funcs, Con{Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers}, q)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step.call(M.mod.with.ts(funcs), Wa.Wasm.func.at(M.mod.with.fs(prog, regs, funcs, k), idx), rest, labels, results, stack, locals, mem)):
  match htgt:
    case Inl{r}:
      (e2, eq1) = r
      u.fallible.call2(prog, regs, funcs, k, idx, q, e2, eq1, rest, labels, results, stack, locals, callers, mem, hcaller)
    case Inr{r1}:
      match r1:
        case Inl{r}:
          (e3, r2) = r
          (eq1, h4) = r2
          u.fallible.call3(prog, regs, funcs, k, idx, h, q, e3, eq1, h4, rest, labels, results, stack, locals, callers, mem, hle, hcaller)
        case Inr{r}:
          (+fn, r2) = r
          (+p, r3) = r2
          (+fregs, r4) = r3
          (+fbody, r5) = r4
          (+fret, r6) = r5
          (+forest, r7) = r6
          (eidx, r8) = r7
          (ef, r9) = r8
          (eqf, r10) = r9
          (heqr, r11) = r10
          (hph, hq60) = r11
          u.fallible.callfn(prog, regs, funcs, k, M, MD, B, mok, idx, h, q, fn, p, fregs, fbody, fret, forest, eidx, ef, eqf, heqr, hph, hq60, rest, labels, results, stack, locals, callers, mem, hle, hcaller)

def u.body.code_step(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), +base: U32, +baseN: Nat, +oom: List<&2, U32>, +res: Nat, +bregs: Nat, +d: Nat, +h: Nat,
  code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +bk: u.BodyKind(base, baseN, oom, res), +er: {results == res : Nat}, +el: {List.length(&2, U32, locals) == Nat.add(baseN, bregs) : Nat},
  +hle: N.Le(h, List.length(&2, U32, stack)), hcok: u.CodeOk(funcs, base, baseN, oom, bregs, code, d, h),
  hlabs: u.InLabs(funcs, base, baseN, oom, bregs, d, labels), hbc: u.BodyCallers(M.mod.with.ts(funcs), funcs, oom, callers)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers,
    Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Wa.Wasm.Frame{code, labels, results, stack, locals}, mem)):
  match code:
    case Nil{}: u.body.end(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, labels, results, stack, locals, callers, mem, bk, er, el, hlabs, hbc)
    case Con{x, +rest}:
      match x:
        case Wa.Wasm.Instr.const{+v}:
          u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, 1n+h, rest, labels, results, Con{v, stack}, locals, callers, bk, er, el, hle, hcok, hlabs, hbc)
        case Wa.Wasm.Instr.local_get{+i}:
          u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, 1n+h, rest, labels, results,
            Con{Maybe.default(&2, U32, List.get(&2, U32, locals, U32.to_nat(i)), 0), stack}, locals, callers, bk, er, el, hle, hcok, hlabs, hbc)
        case Wa.Wasm.Instr.memory_size{}:
          match mem:
            case Wa.Wasm.Memory{p, _, _, _}:
              u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, 1n+h, rest, labels, results, Con{p, stack}, locals, callers, bk, er, el, hle, hcok, hlabs, hbc)
        case Wa.Wasm.Instr.local_set{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}:
              u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, Nat.sub(h, 1n), rest, labels, results, s,
                List.set(&2, U32, locals, U32.to_nat(i), v), callers, bk, er,
                Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), Nat.add(baseN, bregs),
                  u.len.set(locals, U32.to_nat(i), v), el),
                u.le.sub1(h, List.length(&2, U32, s), hle), hcok, hlabs, hbc)
        case Wa.Wasm.Instr.local_tee{+i}:
          match stack:
            case Nil{}: Unit{}
            case Con{+v, +s}:
              u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, h, rest, labels, results, Con{v, s},
                List.set(&2, U32, locals, U32.to_nat(i), v), callers, bk, er,
                Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, locals, U32.to_nat(i), v)), List.length(&2, U32, locals), Nat.add(baseN, bregs),
                  u.len.set(locals, U32.to_nat(i), v), el),
                hle, hcok, hlabs, hbc)
        case Wa.Wasm.Instr.op{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+b, Con{+a, +s}}:
              u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, Nat.sub(h, 1n), rest, labels, results, Con{Wa.Wasm.op(o, a, b), s}, locals, callers,
                bk, er, el, u.le.sub1(h, 1n+List.length(&2, U32, s), hle), hcok, hlabs, hbc)
        case Wa.Wasm.Instr.eqz{}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, h, rest, labels, results, Con{Bool.to_u32(U32.is_zero(a)), s}, locals, callers,
                bk, er, el, hle, hcok, hlabs, hbc)
        case Wa.Wasm.Instr.load{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes},
                    v => u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, h, rest, labels, results, Con{v, s}, locals, callers, bk, er, el, hle, hcok, hlabs, hbc))
        case Wa.Wasm.Instr.load8_u{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{+a, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.loaded.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes},
                    v => u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, h, rest, labels, results, Con{v, s}, locals, callers, bk, er, el, hle, hcok, hlabs, hbc))
        case Wa.Wasm.Instr.store{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes},
                    u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, Nat.sub(h, 2n), rest, labels, results, s, locals, callers, bk, er, el, u.le.sub2(h, List.length(&2, U32, s), hle), hcok, hlabs, hbc))
        case Wa.Wasm.Instr.store8{+o}:
          match stack:
            case Nil{}: Unit{}
            case Con{_, Nil{}}: Unit{}
            case Con{+v, Con{+a, +s}}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  u.stored.pres(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    Wa.Wasm.Memory{p, lim, gs, bytes},
                    u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, Nat.sub(h, 2n), rest, labels, results, s, locals, callers, bk, er, el, u.le.sub2(h, List.length(&2, U32, s), hle), hcok, hlabs, hbc))
        case Wa.Wasm.Instr.memory_grow{}:
          match stack:
            case Nil{}: Unit{}
            case Con{+delta, +s}:
              match mem:
                case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
                  (_, p1) = hcok
                  (_, p2) = p1
                  (+b0, p3) = p2
                  (+br_l, p4) = p3
                  (_, erest) = p4
                  +hr = {(%Equal.sym(List<&2, Wa.Wasm.Instr>, rest,
                    [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
                     Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], erest) :
                    u.CodeOk(funcs, base, baseN, oom, bregs, _, d, 0n); ({==}, (Unit{}, Unit{}))) : u.CodeOk(funcs, base, baseN, oom, bregs, rest, d, 0n)}
                  +n = U32.add(p, delta)
                  u.within.pres(U32.is_ge(n, p) && U32.is_le(n, lim), p, n, lim, gs, bytes, M.mod.with.ts(funcs), funcs, callers, rest, labels, results, s, locals,
                    v => u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, 0n, rest, labels, results, Con{v, s}, locals, callers, bk, er, el, Unit{}, hr, hlabs, hbc))
        case Wa.Wasm.Instr.block{+bt, +body}:
          (ebt, p1) = hcok
          (hb, hr) = p1
          %Equal.sym(Wa.Wasm.Blocktype, bt, Wa.Wasm.Blocktype.empty{}, ebt) :
            u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.block(Wa.Wasm.blocktype(M.mod.with.ts(funcs), _), None{}, body, rest, labels, results, stack, locals, mem))
          u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, 1n+d, 0n, body, Con{Wa.Wasm.Label{0n, None{}, rest, Nat.sub(List.length(&2, U32, stack), 0n)}, labels},
            results, stack, locals, callers, bk, er, el, N.le_zero(List.length(&2, U32, stack)), hb, (hr, (Unit{}, hlabs)), hbc)
        case Wa.Wasm.Instr.loop{+bt, +body}:
          (ebt, p1) = hcok
          (+hb, hr) = p1
          %Equal.sym(Wa.Wasm.Blocktype, bt, Wa.Wasm.Blocktype.empty{}, ebt) :
            u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step.block(Wa.Wasm.blocktype(M.mod.with.ts(funcs), _), Some{body}, body, rest, labels, results, stack, locals, mem))
          u.body.mk(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, 1n+d, 0n, body, Con{Wa.Wasm.Label{0n, Some{body}, rest, Nat.sub(List.length(&2, U32, stack), 0n)}, labels},
            results, stack, locals, callers, bk, er, el, N.le_zero(List.length(&2, U32, stack)), hb, (hr, (hb, hlabs)), hbc)
        case Wa.Wasm.Instr.br{+l}:
          u.body.br(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, callers, mem,
            bk, er, el, hbc, u.inlabs.drop(funcs, base, baseN, oom, bregs, U32.to_nat(l), d, labels, hlabs))
        case Wa.Wasm.Instr.br_if{+l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+c, +s}: u.body.br_if(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, h, U32.is_zero(c), l, rest, labels, results, s, locals, callers, mem, bk, er, el, hle, hcok, hlabs, hbc)
        case Wa.Wasm.Instr.br_table{+ls, +def_l}:
          match stack:
            case Nil{}: Unit{}
            case Con{+i, +s}:
              +t = Wa.Wasm.br_table.target(ls, i, def_l)
              u.body.br(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(t)), results, s, locals, callers, mem,
                bk, er, el, hbc, u.inlabs.drop(funcs, base, baseN, oom, bregs, U32.to_nat(t), d, labels, hlabs))
        case Wa.Wasm.Instr.call{+idx}:
          match hcok:
            case Inl{p}:
              (hinf, hrest) = p
              u.infallible.step_call(prog, regs, funcs, k, M, MD, B, mok, idx, hinf, rest, labels, results, stack, locals, callers, mem,
                +s2 => Inr{u.body.to_fallible(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, 0n, Wa.Wasm.Frame{rest, labels, results, s2, locals}, callers,
                  (bk, (er, (el, (N.le_zero(List.length(&2, U32, s2)), Inl{(d, (hrest, hlabs))})))), hbc)})
            case Inr{p}:
              (+q, p1) = p
              (htgt, p2) = p1
              (hoomc, hrest) = p2
              u.fallible.step_call(prog, regs, funcs, k, M, MD, B, mok, idx, h, q, htgt, rest, labels, results, stack, locals, callers, mem, hle,
                s2 => hq60 => u.body.to_caller(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, d, q, rest, labels, results, s2, locals, callers, bk, er, el, hq60, hoomc, hrest, hlabs, hbc))

def u.bk.con_res(+base: U32, +baseN: Nat, +orest: List<&2, U32>, +res: Nat,
  bk: u.BodyKind(base, baseN, Con{0, orest}, res)) -> {res == 1n+List.length(&2, U32, orest) : Nat}:
  (_, k1) = bk
  (_, k2) = k1
  (_, k3) = k2
  (eres, _) = k3
  eres

def u.body.step_inv.entry(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32,
  +base: U32, +baseN: Nat, +oom: List<&2, U32>, +res: Nat, +bregs: Nat,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +bk: u.BodyKind(base, baseN, oom, res), er: {results == res : Nat}, el: {List.length(&2, U32, locals) == Nat.add(baseN, bregs) : Nat},
  +bt: Wa.Wasm.Blocktype, +body: List<&2, Wa.Wasm.Instr>, +orest: List<&2, U32>,
  elabs: {labels == Nil{} : List<&2, Wa.Wasm.Label>}, ecode: {code == [Wa.Wasm.Instr.block{bt, body}] : List<&2, Wa.Wasm.Instr>},
  ebt: {Wa.Wasm.blocktype(M.mod.with.ts(funcs), bt) == Some{Wa.Wasm.Type{0n, res}} : Maybe<&2, Wa.Wasm.Type>},
  +eo: {oom == Con{0, orest} : List<&2, U32>}, hcok: u.CodeOk(funcs, base, baseN, oom, bregs, body, 0n, 0n),
  hbc: u.BodyCallers(M.mod.with.ts(funcs), funcs, oom, callers)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Wa.Wasm.Frame{code, labels, results, stack, locals}, mem)):
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  %Equal.sym(List<&2, Wa.Wasm.Instr>, code, [Wa.Wasm.Instr.block{bt, body}], ecode) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{_, labels, results, stack, locals}, mem))
  %Equal.sym(List<&2, Wa.Wasm.Label>, labels, Nil{}, elabs) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{[Wa.Wasm.Instr.block{bt, body}], _, results, stack, locals}, mem))
  %Equal.sym(Maybe<&2, Wa.Wasm.Type>, Wa.Wasm.blocktype(ts, bt), Some{Wa.Wasm.Type{0n, res}}, ebt) :
    u.StepPres(ts, funcs, callers, Wa.Wasm.step.block(_, None{}, body, Nil{}, Nil{}, results, stack, locals, mem))
  +eres = u.bk.con_res(base, baseN, orest, res, (%eo : u.BodyKind(base, baseN, _, res); bk))
  +hol = {(%Equal.sym(List<&2, U32>, oom, Con{0, orest}, eo) :
    u.OuterLab(_, res, None{}, Nil{}); (eres, ({==}, {==}))) : u.OuterLab(oom, res, None{}, Nil{})}
  u.body.mk(ts, funcs, base, baseN, oom, res, bregs, 0n, 0n, body, [Wa.Wasm.Label{res, None{}, Nil{}, Nat.sub(List.length(&2, U32, stack), 0n)}],
    results, stack, locals, callers, bk, er, el, N.le_zero(List.length(&2, U32, stack)), hcok, hol, hbc)

def u.body.step_inv(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), +base: U32, +baseN: Nat, +oom: List<&2, U32>, +res: Nat, +bregs: Nat, +h: Nat,
  fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  hb: u.BodyFrame(M.mod.with.ts(funcs), funcs, base, baseN, oom, res, bregs, h, fr),
  hbc: u.BodyCallers(M.mod.with.ts(funcs), funcs, oom, callers)) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, mem)):
  match fr:
    case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
      (bk, b1) = hb
      (er, b2) = b1
      (el, b3) = b2
      (hle, b4) = b3
      match b4:
        case Inl{p}:
          (+d, p1) = p
          (hcok, hlabs) = p1
          u.body.code_step(prog, regs, funcs, k, M, MD, B, mok, base, baseN, oom, res, bregs, d, h, code, labels, results, stack, locals, callers, mem, bk, er, el, hle, hcok, hlabs, hbc)
        case Inr{p}:
          (+bt, p1) = p
          (+body, p2) = p1
          (elabs, p3) = p2
          (ecode, p4) = p3
          (ebt, p5) = p4
          (eoom, hcok) = p5
          (+orest, eo) = eoom
          u.body.step_inv.entry(prog, regs, funcs, k, base, baseN, oom, res, bregs, code, labels, results, stack, locals, callers, mem,
            bk, er, el, bt, body, orest, elabs, ecode, ebt, eo, hcok, hbc)

# Full multi-frame step preservation
def u.full.step_inv(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B), fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  inv: u.FullInv(M.mod.with.ts(funcs), funcs, Con{fr, callers})) ->
  u.StepPres(M.mod.with.ts(funcs), funcs, callers, Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, mem)):
  match fr:
    case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
      match inv:
        case Inl{p}:
          (hng, p1) = p
          (hnl, hs0) = p1
          u.nogrow.step_inv(prog, regs, funcs, k, M, MD, B, mok, code, labels, results, stack, locals, callers, mem, hng, hnl, hs0)
        case Inr{p}:
          (+h, hf) = p
          match hf:
            case Inl{r}:
              (+bregs, r1) = r
              (ec, r2) = r1
              (elabs, r3) = r2
              (eres, r4) = r3
              (el, hrp) = r4
              +ts = M.mod.with.ts(funcs)
              +fs = M.mod.with.fs(prog, regs, funcs, k)
              %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, ec) :
                u.StepPres(ts, funcs, _, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, labels, results, stack, locals}, mem))
              %Equal.sym(List<&2, Wa.Wasm.Label>, labels, Nil{}, elabs) :
                u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, _, results, stack, locals}, mem))
              %Equal.sym(Nat, results, 1n, eres) :
                u.StepPres(ts, funcs, Nil{}, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, Nil{}, _, stack, locals}, mem))
              u.run_pre.step_inv(ts, fs, funcs, bregs, code, stack, locals, mem, el, hrp)
            case Inr{hf1}:
              match hf1:
                case Inl{r}:
                  (+bregs, r1) = r
                  (ec, hb) = r1
                  u.body.step_inv(prog, regs, funcs, k, M, MD, B, mok, 8, 8n, Nil{}, 1n, bregs, h,
                    Wa.Wasm.Frame{code, labels, results, stack, locals}, callers, mem, hb, ec)
                case Inr{hf2}:
                  match hf2:
                    case Inl{r}:
                      (+orest, r1) = r
                      (+bregs, r2) = r1
                      (hb, hc) = r2
                      u.body.step_inv(prog, regs, funcs, k, M, MD, B, mok, 0, 0n, Con{0, orest}, 1n+List.length(&2, U32, orest), bregs, h,
                        Wa.Wasm.Frame{code, labels, results, stack, locals}, callers, mem, hb, hc)
                    case Inr{hf3}:
                      match hf3:
                        case Inl{r}:
                          (eres, r1) = r
                          (el, r2) = r1
                          (hc, r3) = r2
                          match r3:
                            case Inl{e}:
                              (elabs, ecode) = e
                              +ts = M.mod.with.ts(funcs)
                              +fs = M.mod.with.fs(prog, regs, funcs, k)
                              %Equal.sym(Nat, results, 1n, eres) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, labels, _, stack, locals}, mem))
                              %Equal.sym(List<&2, Wa.Wasm.Label>, labels, Nil{}, elabs) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, _, 1n, stack, locals}, mem))
                              %Equal.sym(List<&2, Wa.Wasm.Instr>, code, M.body(Cr.Cir.fn.make()), ecode) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{_, Nil{}, 1n, stack, locals}, mem))
                              u.fn_make.mk(ts, funcs, u.fn_make.body(), [Wa.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, U32, stack), 0n)}],
                                stack, locals, callers, 0n, el, hc, u.fn_make.ok(), ({==}, ({==}, {==})))
                            case Inr{e}:
                              (+d, e1) = e
                              (hcode, hlabs) = e1
                              +ts = M.mod.with.ts(funcs)
                              +fs = M.mod.with.fs(prog, regs, funcs, k)
                              %Equal.sym(Nat, results, 1n, eres) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, labels, _, stack, locals}, mem))
                              u.fn_make.step_inv(prog, regs, funcs, k, code, labels, stack, locals, callers, mem, d, el, hc, hcode, hlabs)
                        case Inr{r}:
                          (eres, r1) = r
                          (hc, r2) = r1
                          match r2:
                            case Inl{e}:
                              (elabs, ecode) = e
                              +ts = M.mod.with.ts(funcs)
                              +fs = M.mod.with.fs(prog, regs, funcs, k)
                              %Equal.sym(Nat, results, 1n, eres) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, labels, _, stack, locals}, mem))
                              %Equal.sym(List<&2, Wa.Wasm.Label>, labels, Nil{}, elabs) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, _, 1n, stack, locals}, mem))
                              %Equal.sym(List<&2, Wa.Wasm.Instr>, code, M.body(Cr.Cir.fn.alloc()), ecode) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{_, Nil{}, 1n, stack, locals}, mem))
                              u.fn_alloc.mk(ts, funcs, u.fn_alloc.body(), [Wa.Wasm.Label{1n, None{}, Nil{}, Nat.sub(List.length(&2, U32, stack), 0n)}],
                                stack, locals, callers, 0n, hc, u.fn_alloc.ok(), ({==}, ({==}, {==})))
                            case Inr{e}:
                              (+d, e1) = e
                              (hcode, hlabs) = e1
                              +ts = M.mod.with.ts(funcs)
                              +fs = M.mod.with.fs(prog, regs, funcs, k)
                              %Equal.sym(Nat, results, 1n, eres) :
                                u.StepPres(ts, funcs, callers, Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{code, labels, _, stack, locals}, mem))
                              u.fn_alloc.step_inv(ts, fs, funcs, code, labels, stack, locals, callers, mem, d, hc, hcode, hlabs)



# Section 6: OOM unwind and multi-frame uniform-fuel lockstep (u.lockstep)
# ------------------------------------------------------------------------

def u.Done1(+k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +frames: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory) -> Data:
  u.EXM(mm => S.EX(n => {Wa.Wasm.call.go(k, ts, fs, frames, mem) == Wa.Wasm.Call.done{[1], mm, n} : Wa.Wasm.Call}))

def u.done1.le(+k1: Nat, +k2: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +frames: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory, h: N.Le(k1, k2), d1: u.Done1(k1, ts, fs, frames, mem)) ->
  u.Done1(k2, ts, fs, frames, mem):
  (+mm, r1) = d1
  (+n, e) = r1
  (mm, (n, u.go.le(k1, k2, ts, fs, frames, mem, [1], mm, n, h, e)))

def u.done1.plus(+k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  es: {Wa.Wasm.step(ts, fs, fr, mem) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step},
  d1: u.Done1(k, ts, fs, Con{fr2, callers}, mem2)) ->
  u.Done1(1n+k, ts, fs, Con{fr, callers}, mem):
  (+mm, r1) = d1
  (+n, e) = r1
  (mm, (1n+n,
    (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, mem), Wa.Wasm.Step.next{fr2, mem2}, es) :
      {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(k, ts, fs, frs, m)) == Wa.Wasm.Call.done{[1], mm, 1n+n} : Wa.Wasm.Call};
     Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
       Wa.Wasm.call.go(k, ts, fs, Con{fr2, callers}, mem2), Wa.Wasm.Call.done{[1], mm, n}, e))))

def u.push_ret(rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>) -> List<&2, Wa.Wasm.Frame>:
  match callers:
    case Nil{}: Nil{}
    case Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals}, rest}

def u.done1.ret(+k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, cfr: Wa.Wasm.Frame, +rest: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +rs: List<&2, U32>, +mem2: Wa.Wasm.Memory,
  es: {Wa.Wasm.step(ts, fs, fr, mem) == Wa.Wasm.Step.done{rs, mem2} : Wa.Wasm.Step},
  d1: u.Done1(k, ts, fs, u.push_ret(rs, Con{cfr, rest}), mem2)) ->
  u.Done1(1n+k, ts, fs, Con{fr, Con{cfr, rest}}, mem):
  match cfr:
    case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
      (+mm, r1) = d1
      (+n, e) = r1
      +cfr2 = {Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals} : Wa.Wasm.Frame}
      (mm, (1n+n,
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, mem), Wa.Wasm.Step.done{rs, mem2}, es) :
          {Wa.Wasm.call.stepped(_, Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, rest}, frs => m => Wa.Wasm.call.go(k, ts, fs, frs, m)) == Wa.Wasm.Call.done{[1], mm, 1n+n} : Wa.Wasm.Call};
         Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
           Wa.Wasm.call.go(k, ts, fs, Con{cfr2, rest}, mem2), Wa.Wasm.Call.done{[1], mm, n}, e))))

# CPS multi-step execution for straight-line unwind segments
def u.Exec(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +frames: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +frames2: List<&2, Wa.Wasm.Frame>, +mem2: Wa.Wasm.Memory, +k: Nat) -> Type:
  @+F: Nat -> u.Done1(F, ts, fs, frames2, mem2) -> u.Done1(Nat.add(k, F), ts, fs, frames, mem)

def u.exec.step(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +fr2: Wa.Wasm.Frame, +mem2: Wa.Wasm.Memory,
  +es: {Wa.Wasm.step(ts, fs, fr, mem) == Wa.Wasm.Step.next{fr2, mem2} : Wa.Wasm.Step}) ->
  u.Exec(ts, fs, Con{fr, callers}, mem, Con{fr2, callers}, mem2, 1n):
  +F => d => u.done1.plus(F, ts, fs, fr, callers, mem, fr2, mem2, es, d)

def u.exec.trans(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +f1: List<&2, Wa.Wasm.Frame>, +m1: Wa.Wasm.Memory,
  +f2: List<&2, Wa.Wasm.Frame>, +m2: Wa.Wasm.Memory,
  +f3: List<&2, Wa.Wasm.Frame>, +m3: Wa.Wasm.Memory, +k1: Nat, +k2: Nat,
  e1: u.Exec(ts, fs, f1, m1, f2, m2, k1), e2: u.Exec(ts, fs, f2, m2, f3, m3, k2)) ->
  u.Exec(ts, fs, f1, m1, f3, m3, Nat.add(k1, k2)):
  +F => d =>
    %Equal.sym(Nat, Nat.add(Nat.add(k1, k2), F), Nat.add(k1, Nat.add(k2, F)), Z.add.assoc(k1, k2, F)) : u.Done1(_, ts, fs, f1, m1)
    e1(Nat.add(k2, F), e2(F, d))

# Pure locals resulting from Cir.code.pops(base, dsts, acc) on vs
def u.pops.locs(+base: U32, dsts: List<&2, Nat>, vs: List<&2, U32>, locals: List<&2, U32>) -> List<&2, U32>:
  match dsts vs:
    case Nil{} _: locals
    case Con{_, _} Nil{}: locals
    case Con{r, drest} Con{v, vrest}:
      List.set(&2, U32, u.pops.locs(base, drest, vrest, locals), U32.to_nat(Cr.Cir.l.of(base, r)), v)

def u.pops.locs.len(+base: U32, dsts: List<&2, Nat>, vs: List<&2, U32>, +locals: List<&2, U32>) ->
  {List.length(&2, U32, u.pops.locs(base, dsts, vs, locals)) == List.length(&2, U32, locals) : Nat}:
  match dsts vs:
    case Nil{} _: {==}
    case Con{_, _} Nil{}: {==}
    case Con{+r, +drest} Con{+v, +vrest}:
      Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, u.pops.locs(base, drest, vrest, locals), U32.to_nat(Cr.Cir.l.of(base, r)), v)),
        List.length(&2, U32, u.pops.locs(base, drest, vrest, locals)), List.length(&2, U32, locals),
        u.len.set(u.pops.locs(base, drest, vrest, locals), U32.to_nat(Cr.Cir.l.of(base, r)), v),
        u.pops.locs.len(base, drest, vrest, locals))

def u.pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def u.pops.exec(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +base: U32,
  dsts: List<&2, Nat>, vs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s0: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  eql: {List.length(&2, Nat, dsts) == List.length(&2, U32, vs) : Nat}) ->
  u.Exec(ts, fs,
    Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, dsts, acc), labels, results, List.append(&2, U32, List.reverse(&2, U32, vs), s0), locals}, callers}, mem,
    Con{Wa.Wasm.Frame{acc, labels, results, s0, u.pops.locs(base, dsts, vs, locals)}, callers}, mem,
    List.length(&2, Nat, dsts)):
  match dsts vs:
    case Nil{} Nil{}: +F => d => d
    case Nil{} Con{+v, +rest}:
      Empty.absurd(u.Exec(ts, fs, Con{Wa.Wasm.Frame{acc, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{v, rest}), s0), locals}, callers}, mem,
        Con{Wa.Wasm.Frame{acc, labels, results, s0, locals}, callers}, mem, 0n),
        u.zero.ne.succ(List.length(&2, U32, rest), eql))
    case Con{+r, +rest} Nil{}:
      Empty.absurd(u.Exec(ts, fs, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, Con{r, rest}, acc), labels, results, s0, locals}, callers}, mem,
        Con{Wa.Wasm.Frame{acc, labels, results, s0, locals}, callers}, mem, 1n+List.length(&2, Nat, rest)),
        u.zero.ne.succ(List.length(&2, Nat, rest), Equal.sym(Nat, 1n+List.length(&2, Nat, rest), 0n, eql)))
    case Con{+r, +drest} Con{+v, +vrest}:
      +eq1 = Equal.cong(Nat, Nat, z => u.pred(z), 1n+List.length(&2, Nat, drest), 1n+List.length(&2, U32, vrest), eql)
      +loc1 = u.pops.locs(base, drest, vrest, locals)
      +loc2 = List.set(&2, U32, loc1, U32.to_nat(Cr.Cir.l.of(base, r)), v)
      ex1 = u.pops.exec(ts, fs, base, drest, vrest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, labels, results, Con{v, s0}, locals, callers, mem, eq1)
      +erw = Equal.trans(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, Con{v, vrest}), s0),
        List.append(&2, U32, List.append(&2, U32, List.reverse(&2, U32, vrest), [v]), s0),
        List.append(&2, U32, List.reverse(&2, U32, vrest), Con{v, s0}),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, s0),
          List.reverse(&2, U32, Con{v, vrest}), List.append(&2, U32, List.reverse(&2, U32, vrest), [v]), u.rev.cons(U32, v, vrest)),
        u.app.assoc(U32, List.reverse(&2, U32, vrest), [v], s0))
      ex_last = u.exec.step(ts, fs,
        Wa.Wasm.Frame{Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, labels, results, Con{v, s0}, loc1}, callers, mem,
        Wa.Wasm.Frame{acc, labels, results, s0, loc2}, mem, {==})
      ex_both = u.exec.trans(ts, fs,
        Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, drest, Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}), labels, results, List.append(&2, U32, List.reverse(&2, U32, vrest), Con{v, s0}), locals}, callers}, mem,
        Con{Wa.Wasm.Frame{Con{Cr.Cir.i.set(Cr.Cir.l.of(base, r)), acc}, labels, results, Con{v, s0}, loc1}, callers}, mem,
        Con{Wa.Wasm.Frame{acc, labels, results, s0, loc2}, callers}, mem,
        List.length(&2, Nat, drest), 1n, ex1, ex_last)
      %Equal.sym(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, Con{v, vrest}), s0), List.append(&2, U32, List.reverse(&2, U32, vrest), Con{v, s0}), erw) :
        u.Exec(ts, fs, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, Con{r, drest}, acc), labels, results, _, locals}, callers}, mem,
          Con{Wa.Wasm.Frame{acc, labels, results, s0, loc2}, callers}, mem, 1n+List.length(&2, Nat, drest))
      %Z.add.comm(List.length(&2, Nat, drest), 1n) :
        u.Exec(ts, fs, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(base, Con{r, drest}, acc), labels, results, List.append(&2, U32, List.reverse(&2, U32, vrest), Con{v, s0}), locals}, callers}, mem,
          Con{Wa.Wasm.Frame{acc, labels, results, s0, loc2}, callers}, mem, _)
      ex_both

# Executing Cir.code.consts(xs, acc) pushes List.reverse(xs) onto stack in len(xs) steps
def u.consts.exec(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  xs: List<&2, U32>, +acc: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory) ->
  u.Exec(ts, fs,
    Con{Wa.Wasm.Frame{Cr.Cir.code.consts(xs, acc), labels, results, stack, locals}, callers}, mem,
    Con{Wa.Wasm.Frame{acc, labels, results, List.append(&2, U32, List.reverse(&2, U32, xs), stack), locals}, callers}, mem,
    List.length(&2, U32, xs)):
  match xs:
    case Nil{}: +F => d => d
    case Con{+x, +rest}:
      ex0 = u.exec.step(ts, fs,
        Wa.Wasm.Frame{Con{Cr.Cir.i.const(x), Cr.Cir.code.consts(rest, acc)}, labels, results, stack, locals}, callers, mem,
        Wa.Wasm.Frame{Cr.Cir.code.consts(rest, acc), labels, results, Con{x, stack}, locals}, mem, {==})
      ex1 = u.consts.exec(ts, fs, rest, acc, labels, results, Con{x, stack}, locals, callers, mem)
      ex_both = u.exec.trans(ts, fs,
        Con{Wa.Wasm.Frame{Cr.Cir.code.consts(Con{x, rest}, acc), labels, results, stack, locals}, callers}, mem,
        Con{Wa.Wasm.Frame{Cr.Cir.code.consts(rest, acc), labels, results, Con{x, stack}, locals}, callers}, mem,
        Con{Wa.Wasm.Frame{acc, labels, results, List.append(&2, U32, List.reverse(&2, U32, rest), Con{x, stack}), locals}, callers}, mem,
        1n, List.length(&2, U32, rest), ex0, ex1)
      +erw = Equal.trans(List<&2, U32>, List.append(&2, U32, List.reverse(&2, U32, rest), Con{x, stack}),
        List.append(&2, U32, List.append(&2, U32, List.reverse(&2, U32, rest), [x]), stack),
        List.append(&2, U32, List.reverse(&2, U32, Con{x, rest}), stack),
        Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.reverse(&2, U32, rest), [x]), stack),
          List.append(&2, U32, List.reverse(&2, U32, rest), Con{x, stack}), u.app.assoc(U32, List.reverse(&2, U32, rest), [x], stack)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, stack),
          List.append(&2, U32, List.reverse(&2, U32, rest), [x]), List.reverse(&2, U32, Con{x, rest}),
          Equal.sym(List<&2, U32>, List.reverse(&2, U32, Con{x, rest}), List.append(&2, U32, List.reverse(&2, U32, rest), [x]), u.rev.cons(U32, x, rest))))
      %erw :
        u.Exec(ts, fs, Con{Wa.Wasm.Frame{Cr.Cir.code.consts(Con{x, rest}, acc), labels, results, stack, locals}, callers}, mem,
          Con{Wa.Wasm.Frame{acc, labels, results, _, locals}, callers}, mem, 1n+List.length(&2, U32, rest))
      ex_both

# Direct Sigma-free outer label lookup helpers using u.lab.h
def u.lab.h(ls: List<&2, Wa.Wasm.Label>) -> Nat:
  match ls:
    case Con{Wa.Wasm.Label{_, _, _, hh}, _}: hh
    case Nil{}: 0n

def u.inlabs.outer.run(+funcs: List<&2, Cr.Cir.Func>, +regs: Nat, d: Nat, labels: List<&2, Wa.Wasm.Label>,
  hlabs: u.InLabs(funcs, 8, 8n, Nil{}, regs, d, labels)) ->
  {List.drop(&2, Wa.Wasm.Label, labels, d) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, d))}] : List<&2, Wa.Wasm.Label>}:
  match d labels:
    case 0n Nil{}: Empty.absurd({Nil{} == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], 0n}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
      (en, p1) = hlabs
      (elp, eaf) = p1
      %Equal.sym(Nat, n, 0n, en) : {[Wa.Wasm.Label{_, lp, af, hh}] == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hh}] : List<&2, Wa.Wasm.Label>}
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) : {[Wa.Wasm.Label{0n, _, af, hh}] == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hh}] : List<&2, Wa.Wasm.Label>}
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, [Wa.Wasm.Instr.local_get{2}], eaf) : {[Wa.Wasm.Label{0n, None{}, _, hh}] == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hh}] : List<&2, Wa.Wasm.Label>}
      {==}
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Con{+l1, +lt}}:
      +ls = {Con{Wa.Wasm.Label{n, lp, af, hh}, Con{l1, lt}} : List<&2, Wa.Wasm.Label>}
      Empty.absurd({ls == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hh}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case 1n+(+p) Nil{}: Empty.absurd({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+p) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], u.lab.h(List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+p))}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      (_, h1) = hlabs
      (_, ho) = h1
      u.inlabs.outer.run(funcs, regs, p, outer, ho)

def u.inlabs.outer.helper(+funcs: List<&2, Cr.Cir.Func>, +orest: List<&2, U32>, +regs: Nat, d: Nat, labels: List<&2, Wa.Wasm.Label>,
  hlabs: u.InLabs(funcs, 0, 0n, Con{0, orest}, regs, d, labels)) ->
  {List.drop(&2, Wa.Wasm.Label, labels, d) == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, d))}] : List<&2, Wa.Wasm.Label>}:
  match d labels:
    case 0n Nil{}: Empty.absurd({Nil{} == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, 0n}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
      (en, p1) = hlabs
      (elp, eaf) = p1
      %Equal.sym(Nat, n, 1n+List.length(&2, U32, orest), en) : {[Wa.Wasm.Label{_, lp, af, hh}] == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
      %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) : {[Wa.Wasm.Label{1n+List.length(&2, U32, orest), _, af, hh}] == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
      %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) : {[Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, _, hh}] == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
      {==}
    case 0n Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Con{+l1, +lt}}:
      +ls = {Con{Wa.Wasm.Label{n, lp, af, hh}, Con{l1, lt}} : List<&2, Wa.Wasm.Label>}
      Empty.absurd({ls == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case 1n+(+p) Nil{}: Empty.absurd({List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+p) == [Wa.Wasm.Label{1n+List.length(&2, U32, orest), None{}, Nil{}, u.lab.h(List.drop(&2, Wa.Wasm.Label, Nil{}, 1n+p))}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case 1n+p Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      (_, h1) = hlabs
      (_, ho) = h1
      u.inlabs.outer.helper(funcs, orest, regs, p, outer, ho)

def u.fn_alloc.outer(labels: List<&2, Wa.Wasm.Label>, hlabs: u.FnAllocLabs(1n, labels)) ->
  {List.drop(&2, Wa.Wasm.Label, labels, 1n) == [Wa.Wasm.Label{1n, None{}, Nil{}, u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, 1n))}] : List<&2, Wa.Wasm.Label>}:
  match labels:
    case Nil{}: Empty.absurd({Nil{} == [Wa.Wasm.Label{1n, None{}, Nil{}, 0n}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      match outer:
        case Nil{}:
          (_, h1) = hlabs
          (_, ho) = h1
          Empty.absurd({Nil{} == [Wa.Wasm.Label{1n, None{}, Nil{}, 0n}] : List<&2, Wa.Wasm.Label>}, ho)
        case Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
          (_, h1) = hlabs
          (_, ho) = h1
          (en, p1) = ho
          (elp, eaf) = p1
          %Equal.sym(Nat, n, 1n, en) : {[Wa.Wasm.Label{_, lp, af, hh}] == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
          %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) : {[Wa.Wasm.Label{1n, _, af, hh}] == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
          %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) : {[Wa.Wasm.Label{1n, None{}, _, hh}] == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
          {==}
        case Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Con{+l1, +lt}}:
          (_, h1) = hlabs
          (_, ho) = h1
          Empty.absurd({Con{Wa.Wasm.Label{n, lp, af, hh}, Con{l1, lt}} == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}, ho)

def u.fn_make.outer(labels: List<&2, Wa.Wasm.Label>, hlabs: u.FnMakeLabs(1n, labels)) ->
  {List.drop(&2, Wa.Wasm.Label, labels, 1n) == [Wa.Wasm.Label{1n, None{}, Nil{}, u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, 1n))}] : List<&2, Wa.Wasm.Label>}:
  match labels:
    case Nil{}: Empty.absurd({Nil{} == [Wa.Wasm.Label{1n, None{}, Nil{}, 0n}] : List<&2, Wa.Wasm.Label>}, hlabs)
    case Con{Wa.Wasm.Label{_, _, _, _}, outer}:
      match outer:
        case Nil{}:
          (_, h1) = hlabs
          (_, ho) = h1
          Empty.absurd({Nil{} == [Wa.Wasm.Label{1n, None{}, Nil{}, 0n}] : List<&2, Wa.Wasm.Label>}, ho)
        case Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Nil{}}:
          (_, h1) = hlabs
          (_, ho) = h1
          (en, p1) = ho
          (elp, eaf) = p1
          %Equal.sym(Nat, n, 1n, en) : {[Wa.Wasm.Label{_, lp, af, hh}] == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
          %Equal.sym(Maybe<&2, List<&2, Wa.Wasm.Instr>>, lp, None{}, elp) : {[Wa.Wasm.Label{1n, _, af, hh}] == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
          %Equal.sym(List<&2, Wa.Wasm.Instr>, af, Nil{}, eaf) : {[Wa.Wasm.Label{1n, None{}, _, hh}] == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}
          {==}
        case Con{Wa.Wasm.Label{+n, +lp, +af, +hh}, Con{+l1, +lt}}:
          (_, h1) = hlabs
          (_, ho) = h1
          Empty.absurd({Con{Wa.Wasm.Label{n, lp, af, hh}, Con{l1, lt}} == [Wa.Wasm.Label{1n, None{}, Nil{}, hh}] : List<&2, Wa.Wasm.Label>}, ho)

# Exact 5-step run exit from [const 1, set 2, br br_l]
def u.exit.run(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +regs: Nat, +br_l: U32,
  +labels: List<&2, Wa.Wasm.Label>, +stack: List<&2, U32>, +locals: List<&2, U32>, +mem: Wa.Wasm.Memory, +hh: Nat,
  el: {List.length(&2, U32, locals) == 8n+regs : Nat},
  edrop: {List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(br_l)) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hh}] : List<&2, Wa.Wasm.Label>}) ->
  u.Done1(5n, ts, fs, [Wa.Wasm.Frame{[Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}], labels, 1n, stack, locals}], mem):
  +loc2 = List.set(&2, U32, locals, 2n, 1)
  +h2l = N.le_rw_r(3n, 8n+regs, List.length(&2, U32, locals), Equal.sym(Nat, List.length(&2, U32, locals), 8n+regs, el), Unit{})
  +eg2 = u.get.set(locals, 2n, 1, h2l)
  +kept = List.append(&2, U32, List.take(&2, U32, stack, 0n), List.drop(&2, U32, stack, Nat.sub(List.length(&2, U32, stack), hh)))
  +fr3 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br{br_l}], labels, 1n, stack, loc2} : Wa.Wasm.Frame}
  +fr4 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.local_get{2}], Nil{}, 1n, kept, loc2} : Wa.Wasm.Frame}
  +fr5 = {Wa.Wasm.Frame{Nil{}, Nil{}, 1n, Con{1, kept}, loc2} : Wa.Wasm.Frame}
  +es3 = {(%Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(br_l)),
      [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], hh}], edrop) :
      {Wa.Wasm.step.br(_, 1n, stack, loc2, mem) == Wa.Wasm.Step.next{fr4, mem} : Wa.Wasm.Step}; {==}) :
    {Wa.Wasm.step(ts, fs, fr3, mem) == Wa.Wasm.Step.next{fr4, mem} : Wa.Wasm.Step}}
  +es4 = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, loc2, 2n), Some{1}, eg2) :
      {Wa.Wasm.Step.next{Wa.Wasm.Frame{Nil{}, Nil{}, 1n, Con{Maybe.default(&2, U32, _, 0), kept}, loc2}, mem} == Wa.Wasm.Step.next{fr5, mem} : Wa.Wasm.Step}; {==}) :
    {Wa.Wasm.step(ts, fs, fr4, mem) == Wa.Wasm.Step.next{fr5, mem} : Wa.Wasm.Step}}
  +d5 = {(mem, (1n, (%Equal.sym(List<&2, U32>, List.take(&2, U32, kept, 0n), Nil{}, u.take0(kept)) :
      {Wa.Wasm.Call.done{List.reverse.go(&2, U32, _, [1]), mem, 1n} == Wa.Wasm.Call.done{[1], mem, 1n} : Wa.Wasm.Call}; {==}))) : u.Done1(1n, ts, fs, [fr5], mem)}
  +d4 = u.done1.plus(1n, ts, fs, fr4, Nil{}, mem, fr5, mem, es4, d5)
  +d3 = u.done1.plus(2n, ts, fs, fr3, Nil{}, mem, fr4, mem, es3, d4)
  +d2 = u.done1.plus(3n, ts, fs, Wa.Wasm.Frame{[Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}], labels, 1n, Con{1, stack}, locals}, Nil{}, mem, fr3, mem, {==}, d3)
  u.done1.plus(4n, ts, fs, Wa.Wasm.Frame{[Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}], labels, 1n, stack, locals}, Nil{}, mem,
    Wa.Wasm.Frame{[Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}], labels, 1n, Con{1, stack}, locals}, mem, {==}, d2)

def u.len0.nil(-A: Data, xs: List<&2, A>, e: {List.length(&2, A, xs) == 0n : Nat}) -> {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case Con{x, +rest}: Empty.absurd({Con{x, rest} == Nil{} : List<&2, A>}, u.zero.ne.succ(List.length(&2, A, rest), Equal.sym(Nat, 1n+List.length(&2, A, rest), 0n, e)))

def u.pops.oom.get(+base: U32, +baseN: Nat, +regs: Nat, +r0: Nat, +rrest: List<&2, Nat>, +vrest: List<&2, U32>, +locals: List<&2, U32>,
  el: {List.length(&2, U32, locals) == Nat.add(baseN, regs) : Nat},
  hr0: N.Le(1n+r0, regs), hlof: {U32.to_nat(Cr.Cir.l.of(base, r0)) == Nat.add(baseN, r0) : Nat}) ->
  {List.get(&2, U32, u.pops.locs(base, Con{r0, rrest}, Con{0, vrest}, locals), U32.to_nat(Cr.Cir.l.of(base, r0))) == Some{0} : Maybe<&2, U32>}:
  +loc1 = u.pops.locs(base, rrest, vrest, locals)
  +el1 = Equal.trans(Nat, List.length(&2, U32, loc1), List.length(&2, U32, locals), Nat.add(baseN, regs), u.pops.locs.len(base, rrest, vrest, locals), el)
  +lr0 = Cr.Cir.l.of(base, r0)
  +hbound = N.le_rw_l(1n+Nat.add(baseN, r0), 1n+U32.to_nat(lr0), List.length(&2, U32, loc1),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(baseN, r0), U32.to_nat(lr0), Equal.sym(Nat, U32.to_nat(lr0), Nat.add(baseN, r0), hlof)),
    N.le_rw_r(1n+Nat.add(baseN, r0), Nat.add(baseN, regs), List.length(&2, U32, loc1), Equal.sym(Nat, List.length(&2, U32, loc1), Nat.add(baseN, regs), el1),
      N.le_rw_l(Nat.add(baseN, 1n+r0), 1n+Nat.add(baseN, r0), Nat.add(baseN, regs), N.add_succ_r(baseN, r0),
        N.add_mono(baseN, baseN, 1n+r0, regs, N.le_refl(baseN), hr0))))
  u.get.set(loc1, U32.to_nat(lr0), 0, hbound)

# 5 steps of check_oom header when locals[lr0] == 0
def u.check_oom.exec(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +lr0: U32, +oom: List<&2, U32>, +d: Nat, +acc: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s0: List<&2, U32>, +locals: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory,
  +eg0: {List.get(&2, U32, locals, U32.to_nat(lr0)) == Some{0} : Maybe<&2, U32>}) ->
  u.Exec(ts, fs,
    Con{Wa.Wasm.Frame{Cr.Cir.code.check_oom(lr0, oom, d, acc), labels, results, s0, locals}, callers}, mem,
    Con{Wa.Wasm.Frame{[Cr.Cir.code.oom(oom, 1n+d)], Con{Wa.Wasm.Label{0n, None{}, acc, Nat.sub(List.length(&2, U32, s0), 0n)}, labels}, results, s0, locals}, callers}, mem,
    5n):
  +L1 = {Wa.Wasm.Label{0n, None{}, acc, Nat.sub(List.length(&2, U32, s0), 0n)} : Wa.Wasm.Label}
  +f0 = {Wa.Wasm.Frame{Cr.Cir.code.check_oom(lr0, oom, d, acc), labels, results, s0, locals} : Wa.Wasm.Frame}
  +f1 = {Wa.Wasm.Frame{[Cr.Cir.i.get(lr0), Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, results, s0, locals} : Wa.Wasm.Frame}
  +f2 = {Wa.Wasm.Frame{[Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, results, Con{0, s0}, locals} : Wa.Wasm.Frame}
  +f3 = {Wa.Wasm.Frame{[Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, results, Con{0, Con{0, s0}}, locals} : Wa.Wasm.Frame}
  +f4 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, results, Con{0, s0}, locals} : Wa.Wasm.Frame}
  +f5 = {Wa.Wasm.Frame{[Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, results, s0, locals} : Wa.Wasm.Frame}
  +es1 = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, locals, U32.to_nat(lr0)), Some{0}, eg0) :
      {Wa.Wasm.Step.next{Wa.Wasm.Frame{[Cr.Cir.i.const(0), Cr.Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, results, Con{Maybe.default(&2, U32, _, 0), s0}, locals}, mem} == Wa.Wasm.Step.next{f2, mem} : Wa.Wasm.Step}; {==}) :
    {Wa.Wasm.step(ts, fs, f1, mem) == Wa.Wasm.Step.next{f2, mem} : Wa.Wasm.Step}}
  +F => d5 =>
    +d4 = u.done1.plus(F, ts, fs, f4, callers, mem, f5, mem, {==}, d5)
    +d3 = u.done1.plus(1n+F, ts, fs, f3, callers, mem, f4, mem, {==}, d4)
    +d2 = u.done1.plus(2n+F, ts, fs, f2, callers, mem, f3, mem, {==}, d3)
    +d1 = u.done1.plus(3n+F, ts, fs, f1, callers, mem, f2, mem, es1, d2)
    u.done1.plus(4n+F, ts, fs, f0, callers, mem, f1, mem, {==}, d1)

def u.done1.zero(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +frs: List<&2, Wa.Wasm.Frame>,
  +mem: Wa.Wasm.Memory, d: u.Done1(0n, ts, fs, frs, mem)) -> Empty:
  (m1, d1) = d
  (k, e) = d1
  u.call.done.inj(Wa.Wasm.Call.not_done{}, [1], m1, k, e)

# Unwinding OOM through callers in <= 140 * len(callers) steps
def u.unwind.make(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  rest: List<&2, Wa.Wasm.Frame>, +q: Nat, +vrest: List<&2, U32>, +mem: Wa.Wasm.Memory,
  eq: {1n+List.length(&2, U32, vrest) == q : Nat}, eq1: {q == 1n : Nat}, er: {results == 1n : Nat},
  el: {List.length(&2, U32, locals) == 6n : Nat},
  ecode: {code == [Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0},
    Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>},
  hlabs: u.FnMakeLabs(1n, labels),
  ih: u.Done1(u.mul140(List.length(&2, Wa.Wasm.Frame, rest)), ts, fs, u.push_ret([0], rest), mem)) ->
  u.Done1(140n+u.mul140(List.length(&2, Wa.Wasm.Frame, rest)), ts, fs,
    Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, rest}, mem):
  match rest:
    case Nil{}: Empty.absurd(u.Done1(140n, ts, fs, Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Nil{}}, mem), u.done1.zero(ts, fs, Nil{}, mem, ih))
    case Con{+cfr, +rrest}:
      +ev0 = u.len0.nil(U32, vrest, Equal.cong(Nat, Nat, z => u.pred(z), 1n+List.length(&2, U32, vrest), 1n, Equal.trans(Nat, 1n+List.length(&2, U32, vrest), q, 1n, eq, eq1)))
      +K = u.mul140(1n+List.length(&2, Wa.Wasm.Frame, rrest))
      +loc2 = List.set(&2, U32, locals, 4n, 0)
      +h4l = N.le_rw_r(5n, 6n, List.length(&2, U32, locals), Equal.sym(Nat, List.length(&2, U32, locals), 6n, el), Unit{})
      +eg4 = u.get.set(locals, 4n, 0, h4l)
      +hh = u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, 1n))
      +edrop = u.fn_make.outer(labels, hlabs)
      +tail_s = List.drop(&2, U32, Con{0, stack}, Nat.sub(1n+List.length(&2, U32, stack), hh))
      +kept = List.append(&2, U32, [0], tail_s)
      +f0 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, stack}, locals} : Wa.Wasm.Frame}
      +f1 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, stack, loc2} : Wa.Wasm.Frame}
      +f2 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, stack}, loc2} : Wa.Wasm.Frame}
      +f3 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, Con{0, stack}}, loc2} : Wa.Wasm.Frame}
      +f4 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, stack}, loc2} : Wa.Wasm.Frame}
      +f5 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, stack, loc2} : Wa.Wasm.Frame}
      +f6 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, stack}, loc2} : Wa.Wasm.Frame}
      +f7 = {Wa.Wasm.Frame{Nil{}, Nil{}, 1n, kept, loc2} : Wa.Wasm.Frame}
      +es1 = {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, loc2, 4n), Some{0}, eg4) :
          {Wa.Wasm.Step.next{Wa.Wasm.Frame{[Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{Maybe.default(&2, U32, _, 0), stack}, loc2}, mem} == Wa.Wasm.Step.next{f2, mem} : Wa.Wasm.Step}; {==}) :
        {Wa.Wasm.step(ts, fs, f1, mem) == Wa.Wasm.Step.next{f2, mem} : Wa.Wasm.Step}}
      +es6 = {(%Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, labels, 1n), [Wa.Wasm.Label{1n, None{}, Nil{}, hh}], edrop) :
          {Wa.Wasm.step.br(_, 1n, Con{0, stack}, loc2, mem) == Wa.Wasm.Step.next{f7, mem} : Wa.Wasm.Step};
        %Equal.sym(List<&2, U32>, List.take(&2, U32, stack, 0n), Nil{}, u.take0(stack)) :
          {Wa.Wasm.Step.next{Wa.Wasm.Frame{Nil{}, Nil{}, 1n, Con{0, List.append(&2, U32, _, tail_s)}, loc2}, mem} == Wa.Wasm.Step.next{f7, mem} : Wa.Wasm.Step}; {==}) :
        {Wa.Wasm.step(ts, fs, f6, mem) == Wa.Wasm.Step.next{f7, mem} : Wa.Wasm.Step}}
      +es7 = {(%Equal.sym(List<&2, U32>, List.take(&2, U32, tail_s, 0n), Nil{}, u.take0(tail_s)) :
          {Wa.Wasm.Step.done{List.reverse.go(&2, U32, _, [0]), mem} == Wa.Wasm.Step.done{[0], mem} : Wa.Wasm.Step}; {==}) :
        {Wa.Wasm.step(ts, fs, f7, mem) == Wa.Wasm.Step.done{[0], mem} : Wa.Wasm.Step}}
      +d7 = u.done1.ret(K, ts, fs, f7, cfr, rrest, mem, [0], mem, es7, ih)
      +d6 = u.done1.plus(1n+K, ts, fs, f6, Con{cfr, rrest}, mem, f7, mem, es6, d7)
      +d5 = u.done1.plus(2n+K, ts, fs, f5, Con{cfr, rrest}, mem, f6, mem, {==}, d6)
      +d4 = u.done1.plus(3n+K, ts, fs, f4, Con{cfr, rrest}, mem, f5, mem, {==}, d5)
      +d3 = u.done1.plus(4n+K, ts, fs, f3, Con{cfr, rrest}, mem, f4, mem, {==}, d4)
      +d2 = u.done1.plus(5n+K, ts, fs, f2, Con{cfr, rrest}, mem, f3, mem, {==}, d3)
      +d1 = u.done1.plus(6n+K, ts, fs, f1, Con{cfr, rrest}, mem, f2, mem, es1, d2)
      +d0 = u.done1.plus(7n+K, ts, fs, f0, Con{cfr, rrest}, mem, f1, mem, {==}, d1)
      +dlift = u.done1.le(8n+K, 140n+K, ts, fs, Con{f0, Con{cfr, rrest}}, mem, Z.le.add_r(8n, 140n, K, Unit{}), d0)
      %Equal.sym(List<&2, Wa.Wasm.Instr>, code,
        [Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], ecode) :
        u.Done1(140n+K, ts, fs, Con{Wa.Wasm.Frame{_, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Con{cfr, rrest}}, mem)
      %Equal.sym(Nat, results, 1n, er) :
        u.Done1(140n+K, ts, fs, Con{Wa.Wasm.Frame{[Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, _, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Con{cfr, rrest}}, mem)
      %Equal.sym(List<&2, U32>, vrest, Nil{}, ev0) :
        u.Done1(140n+K, ts, fs, Con{Wa.Wasm.Frame{[Wa.Wasm.Instr.local_set{4}, Wa.Wasm.Instr.local_get{4}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, List.append(&2, U32, List.reverse(&2, U32, Con{0, _}), stack), locals}, Con{cfr, rrest}}, mem)
      dlift

def u.unwind.run.go(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +rest: List<&2, Wa.Wasm.Frame>, +q: Nat, +vrest: List<&2, U32>, +mem: Wa.Wasm.Memory,
  +regs: Nat, +d: Nat, +r0: Nat, +rrest: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>,
  eq: {1n+List.length(&2, U32, vrest) == q : Nat}, erest: {rest == Nil{} : List<&2, Wa.Wasm.Frame>},
  er: {results == 1n : Nat}, +el: {List.length(&2, U32, locals) == 8n+regs : Nat}, hq60: N.Le(q, 60n),
  hr0: N.Le(1n+r0, regs), hlof: {U32.to_nat(Cr.Cir.l.of(8, r0)) == 8n+r0 : Nat},
  +eqr: {1n+List.length(&2, Nat, rrest) == q : Nat}, htf: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  ecode: {code == Cr.Cir.code.pops(8, Con{r0, rrest}, Cr.Cir.code.check_oom(Cr.Cir.l.of(8, r0), Nil{}, d, acc)) : List<&2, Wa.Wasm.Instr>},
  hlabs: u.InLabs(funcs, 8, 8n, Nil{}, regs, d, labels)) ->
  u.Done1(140n+u.mul140(List.length(&2, Wa.Wasm.Frame, rest)), ts, fs,
    Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, rest}, mem):
  +eqrv = Equal.trans(Nat, 1n+List.length(&2, Nat, rrest), q, 1n+List.length(&2, U32, vrest), eqr, Equal.sym(Nat, 1n+List.length(&2, U32, vrest), q, eq))
  +lr0 = Cr.Cir.l.of(8, r0)
  +loc2 = u.pops.locs(8, Con{r0, rrest}, Con{0, vrest}, locals)
  +el2 = Equal.trans(Nat, List.length(&2, U32, loc2), List.length(&2, U32, locals), 8n+regs, u.pops.locs.len(8, Con{r0, rrest}, Con{0, vrest}, locals), el)
  +eg0 = u.pops.oom.get(8, 8n, regs, r0, rrest, vrest, locals, el, hr0, hlof)
  ex_pop = u.pops.exec(ts, fs, 8, Con{r0, rrest}, Con{0, vrest}, Cr.Cir.code.check_oom(lr0, Nil{}, d, acc), labels, 1n, stack, locals, Nil{}, mem, eqrv)
  ex_chk = u.check_oom.exec(ts, fs, lr0, Nil{}, d, acc, labels, 1n, stack, loc2, Nil{}, mem, eg0)
  +ohh = u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, d))
  +edrop0 = u.inlabs.outer.run(funcs, regs, d, labels, hlabs)
  +L1 = {Wa.Wasm.Label{0n, None{}, acc, Nat.sub(List.length(&2, U32, stack), 0n)} : Wa.Wasm.Label}
  +L2 = {Wa.Wasm.Label{0n, None{}, Nil{}, Nat.sub(List.length(&2, U32, stack), 0n)} : Wa.Wasm.Label}
  +edrop = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+d)), 2n+d, htf) :
      {List.drop(&2, Wa.Wasm.Label, Con{L2, Con{L1, labels}}, _) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], ohh}] : List<&2, Wa.Wasm.Label>}; edrop0) :
    {List.drop(&2, Wa.Wasm.Label, Con{L2, Con{L1, labels}}, U32.to_nat(U32.from_nat(2n+d))) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], ohh}] : List<&2, Wa.Wasm.Label>}}
  +d_exit = u.exit.run(ts, fs, regs, U32.from_nat(2n+d), Con{L2, Con{L1, labels}}, stack, loc2, mem, ohh, el2, edrop)
  +d_blk = u.done1.plus(5n, ts, fs,
    Wa.Wasm.Frame{[Cr.Cir.code.oom(Nil{}, 1n+d)], Con{L1, labels}, 1n, stack, loc2}, Nil{}, mem,
    Wa.Wasm.Frame{[Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{U32.from_nat(2n+d)}], Con{L2, Con{L1, labels}}, 1n, stack, loc2}, mem, {==}, d_exit)
  +d_all = ex_pop(11n, ex_chk(6n, d_blk))
  +hbound = N.le_trans(Nat.add(1n+List.length(&2, Nat, rrest), 11n), Nat.add(60n, 11n), 140n,
    Z.le.add_r(1n+List.length(&2, Nat, rrest), 60n, 11n, N.le_rw_l(q, 1n+List.length(&2, Nat, rrest), 60n, Equal.sym(Nat, 1n+List.length(&2, Nat, rrest), q, eqr), hq60)), Unit{})
  +dlift = u.done1.le(Nat.add(1n+List.length(&2, Nat, rrest), 11n), 140n, ts, fs,
    [Wa.Wasm.Frame{Cr.Cir.code.pops(8, Con{r0, rrest}, Cr.Cir.code.check_oom(lr0, Nil{}, d, acc)), labels, 1n, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}], mem,
    hbound, d_all)
  %Equal.sym(List<&2, Wa.Wasm.Frame>, rest, Nil{}, erest) :
    u.Done1(140n+u.mul140(List.length(&2, Wa.Wasm.Frame, _)), ts, fs, Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, _}, mem)
  %Equal.sym(List<&2, Wa.Wasm.Instr>, code, Cr.Cir.code.pops(8, Con{r0, rrest}, Cr.Cir.code.check_oom(lr0, Nil{}, d, acc)), ecode) :
    u.Done1(140n, ts, fs, [Wa.Wasm.Frame{_, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}], mem)
  %Equal.sym(Nat, results, 1n, er) :
    u.Done1(140n, ts, fs, [Wa.Wasm.Frame{Cr.Cir.code.pops(8, Con{r0, rrest}, Cr.Cir.code.check_oom(lr0, Nil{}, d, acc)), labels, _, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}], mem)
  dlift

def u.unwind.run(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +rest: List<&2, Wa.Wasm.Frame>, +q: Nat, +vrest: List<&2, U32>, +mem: Wa.Wasm.Memory,
  +regs: Nat, +d: Nat,
  eq: {1n+List.length(&2, U32, vrest) == q : Nat}, erest: {rest == Nil{} : List<&2, Wa.Wasm.Frame>},
  er: {results == 1n : Nat}, el: {List.length(&2, U32, locals) == 8n+regs : Nat}, hq60: N.Le(q, 60n),
  hoomc: u.OomCont(8, 8n, Nil{}, d, regs, q, code), hlabs: u.InLabs(funcs, 8, 8n, Nil{}, regs, d, labels)) ->
  u.Done1(140n+u.mul140(List.length(&2, Wa.Wasm.Frame, rest)), ts, fs,
    Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, rest}, mem):
  (+r0, c1) = hoomc
  (+rrest, c2) = c1
  (+acc, c3) = c2
  (hr0, c4) = c3
  (hlof, c5) = c4
  (eqr, c6) = c5
  (htf, ecode) = c6
  u.unwind.run.go(ts, fs, funcs, code, labels, results, stack, locals, rest, q, vrest, mem, regs, d, r0, rrest, acc, eq, erest, er, el, hq60, hr0, hlof, eqr, htf, ecode, hlabs)

def u.unwind.helper.go(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +cfr: Wa.Wasm.Frame, +rrest_fr: List<&2, Wa.Wasm.Frame>, +q: Nat, +vrest: List<&2, U32>, +mem: Wa.Wasm.Memory,
  +orest: List<&2, U32>, +regs: Nat, +d: Nat, +r0: Nat, +rrest: List<&2, Nat>, +acc: List<&2, Wa.Wasm.Instr>,
  eq: {1n+List.length(&2, U32, vrest) == q : Nat},
  hres60: N.Le(1n+List.length(&2, U32, orest), 60n),
  er: {results == 1n+List.length(&2, U32, orest) : Nat}, +el: {List.length(&2, U32, locals) == regs : Nat}, hq60: N.Le(q, 60n),
  hr0: N.Le(1n+r0, regs), hlof: {U32.to_nat(Cr.Cir.l.of(0, r0)) == r0 : Nat},
  +eqr: {1n+List.length(&2, Nat, rrest) == q : Nat}, htf: {U32.to_nat(U32.from_nat(2n+d)) == 2n+d : Nat},
  ecode: {code == Cr.Cir.code.pops(0, Con{r0, rrest}, Cr.Cir.code.check_oom(Cr.Cir.l.of(0, r0), Con{0, orest}, d, acc)) : List<&2, Wa.Wasm.Instr>},
  hlabs: u.InLabs(funcs, 0, 0n, Con{0, orest}, regs, d, labels),
  ih: u.Done1(u.mul140(1n+List.length(&2, Wa.Wasm.Frame, rrest_fr)), ts, fs, u.push_ret(Con{0, orest}, Con{cfr, rrest_fr}), mem)) ->
  u.Done1(140n+u.mul140(1n+List.length(&2, Wa.Wasm.Frame, rrest_fr)), ts, fs,
    Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Con{cfr, rrest_fr}}, mem):
  +oom = {Con{0, orest} : List<&2, U32>}
  +res = {1n+List.length(&2, U32, orest) : Nat}
  +K = u.mul140(1n+List.length(&2, Wa.Wasm.Frame, rrest_fr))
  +eqrv = Equal.trans(Nat, 1n+List.length(&2, Nat, rrest), q, 1n+List.length(&2, U32, vrest), eqr, Equal.sym(Nat, 1n+List.length(&2, U32, vrest), q, eq))
  +lr0 = Cr.Cir.l.of(0, r0)
  +loc2 = u.pops.locs(0, Con{r0, rrest}, Con{0, vrest}, locals)
  +eg0 = u.pops.oom.get(0, 0n, regs, r0, rrest, vrest, locals, el, hr0, hlof)
  ex_pop = u.pops.exec(ts, fs, 0, Con{r0, rrest}, Con{0, vrest}, Cr.Cir.code.check_oom(lr0, oom, d, acc), labels, res, stack, locals, Con{cfr, rrest_fr}, mem, eqrv)
  ex_chk = u.check_oom.exec(ts, fs, lr0, oom, d, acc, labels, res, stack, loc2, Con{cfr, rrest_fr}, mem, eg0)
  +ohh = u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, d))
  +edrop0 = u.inlabs.outer.helper(funcs, orest, regs, d, labels, hlabs)
  +L1 = {Wa.Wasm.Label{0n, None{}, acc, Nat.sub(List.length(&2, U32, stack), 0n)} : Wa.Wasm.Label}
  +L2 = {Wa.Wasm.Label{0n, None{}, Nil{}, Nat.sub(List.length(&2, U32, stack), 0n)} : Wa.Wasm.Label}
  +edrop = {(%Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+d)), 2n+d, htf) :
      {List.drop(&2, Wa.Wasm.Label, Con{L2, Con{L1, labels}}, _) == [Wa.Wasm.Label{res, None{}, Nil{}, ohh}] : List<&2, Wa.Wasm.Label>}; edrop0) :
    {List.drop(&2, Wa.Wasm.Label, Con{L2, Con{L1, labels}}, U32.to_nat(U32.from_nat(2n+d))) == [Wa.Wasm.Label{res, None{}, Nil{}, ohh}] : List<&2, Wa.Wasm.Label>}}
  +st_consts = List.append(&2, U32, List.reverse(&2, U32, oom), stack)
  +erlen = u.len.rev(U32, oom)
  +etk1 = Equal.trans(List<&2, U32>, List.take(&2, U32, st_consts, res), List.take(&2, U32, st_consts, List.length(&2, U32, List.reverse(&2, U32, oom))), List.reverse(&2, U32, oom),
    Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, st_consts, z), res, List.length(&2, U32, List.reverse(&2, U32, oom)), Equal.sym(Nat, List.length(&2, U32, List.reverse(&2, U32, oom)), res, erlen)),
    u.take.app(U32, List.reverse(&2, U32, oom), stack))
  +tail_s = List.drop(&2, U32, st_consts, Nat.sub(List.length(&2, U32, st_consts), ohh))
  +kept = List.append(&2, U32, List.reverse(&2, U32, oom), tail_s)
  +etk2 = Equal.trans(List<&2, U32>, List.take(&2, U32, kept, res), List.take(&2, U32, kept, List.length(&2, U32, List.reverse(&2, U32, oom))), List.reverse(&2, U32, oom),
    Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, kept, z), res, List.length(&2, U32, List.reverse(&2, U32, oom)), Equal.sym(Nat, List.length(&2, U32, List.reverse(&2, U32, oom)), res, erlen)),
    u.take.app(U32, List.reverse(&2, U32, oom), tail_s))
  +eres_eq = Equal.trans(List<&2, U32>, Wa.Wasm.results(kept, res), List.reverse(&2, U32, List.reverse(&2, U32, oom)), oom,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.reverse(&2, U32, z), List.take(&2, U32, kept, res), List.reverse(&2, U32, oom), etk2),
    u.rev.rev(U32, oom))
  +fr_br = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br{U32.from_nat(2n+d)}], Con{L2, Con{L1, labels}}, res, st_consts, loc2} : Wa.Wasm.Frame}
  +fr_end = {Wa.Wasm.Frame{Nil{}, Nil{}, res, kept, loc2} : Wa.Wasm.Frame}
  +es_br = {(%Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, Con{L2, Con{L1, labels}}, U32.to_nat(U32.from_nat(2n+d))), [Wa.Wasm.Label{res, None{}, Nil{}, ohh}], edrop) :
      {Wa.Wasm.step.br(_, res, st_consts, loc2, mem) == Wa.Wasm.Step.next{fr_end, mem} : Wa.Wasm.Step};
    Equal.cong(List<&2, U32>, Wa.Wasm.Step, z => Wa.Wasm.Step.next{Wa.Wasm.Frame{Nil{}, Nil{}, res, List.append(&2, U32, z, tail_s), loc2}, mem},
      List.take(&2, U32, st_consts, res), List.reverse(&2, U32, oom), etk1)) :
    {Wa.Wasm.step(ts, fs, fr_br, mem) == Wa.Wasm.Step.next{fr_end, mem} : Wa.Wasm.Step}}
  +es_end = {Equal.cong(List<&2, U32>, Wa.Wasm.Step, z => Wa.Wasm.Step.done{z, mem}, Wa.Wasm.results(kept, res), oom, eres_eq) :
    {Wa.Wasm.step(ts, fs, fr_end, mem) == Wa.Wasm.Step.done{oom, mem} : Wa.Wasm.Step}}
  +d_end = u.done1.ret(K, ts, fs, fr_end, cfr, rrest_fr, mem, oom, mem, es_end, ih)
  +d_br = u.done1.plus(1n+K, ts, fs, fr_br, Con{cfr, rrest_fr}, mem, fr_end, mem, es_br, d_end)
  ex_c = u.consts.exec(ts, fs, oom, [Wa.Wasm.Instr.br{U32.from_nat(2n+d)}], Con{L2, Con{L1, labels}}, res, stack, loc2, Con{cfr, rrest_fr}, mem)
  +d_c = ex_c(2n+K, d_br)
  +d_blk = u.done1.plus(Nat.add(res, 2n+K), ts, fs,
    Wa.Wasm.Frame{[Cr.Cir.code.oom(oom, 1n+d)], Con{L1, labels}, res, stack, loc2}, Con{cfr, rrest_fr}, mem,
    Wa.Wasm.Frame{Cr.Cir.code.consts(oom, [Wa.Wasm.Instr.br{U32.from_nat(2n+d)}]), Con{L2, Con{L1, labels}}, res, stack, loc2}, mem, {==}, d_c)
  +d_all = ex_pop(6n+Nat.add(res, 2n+K), ex_chk(1n+Nat.add(res, 2n+K), d_blk))
  +Q = {1n+List.length(&2, Nat, rrest) : Nat}
  +hQ60 = N.le_rw_l(q, Q, 60n, Equal.sym(Nat, Q, q, eqr), hq60)
  +htot1 = N.le_rw_l(Nat.add(Nat.add(Q, Nat.add(res, 8n)), K), Nat.add(Q, 6n+Nat.add(res, 2n+K)), 140n+K,
    Equal.trans(Nat, Nat.add(Nat.add(Q, Nat.add(res, 8n)), K), Nat.add(Q, Nat.add(Nat.add(res, 8n), K)), Nat.add(Q, 6n+Nat.add(res, 2n+K)),
      Z.add.assoc(Q, Nat.add(res, 8n), K),
      Equal.cong(Nat, Nat, z => Nat.add(Q, z), Nat.add(Nat.add(res, 8n), K), 6n+Nat.add(res, 2n+K),
        Equal.trans(Nat, Nat.add(Nat.add(res, 8n), K), Nat.add(res, 8n+K), 6n+Nat.add(res, 2n+K),
          Z.add.assoc(res, 8n, K), CS.shk(res, 6n, 2n+K)))),
    Z.le.add_r(Nat.add(Q, Nat.add(res, 8n)), 140n, K,
      N.le_trans(Nat.add(Q, Nat.add(res, 8n)), Nat.add(60n, Nat.add(60n, 8n)), 140n,
        N.add_mono(Q, 60n, Nat.add(res, 8n), Nat.add(60n, 8n), hQ60, Z.le.add_r(res, 60n, 8n, hres60)), Unit{})))
  +dlift = u.done1.le(Nat.add(Q, 6n+Nat.add(res, 2n+K)), 140n+K, ts, fs,
    Con{Wa.Wasm.Frame{Cr.Cir.code.pops(0, Con{r0, rrest}, Cr.Cir.code.check_oom(lr0, oom, d, acc)), labels, res, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Con{cfr, rrest_fr}}, mem,
    htot1, d_all)
  %Equal.sym(List<&2, Wa.Wasm.Instr>, code, Cr.Cir.code.pops(0, Con{r0, rrest}, Cr.Cir.code.check_oom(lr0, oom, d, acc)), ecode) :
    u.Done1(140n+K, ts, fs, Con{Wa.Wasm.Frame{_, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Con{cfr, rrest_fr}}, mem)
  %Equal.sym(Nat, results, res, er) :
    u.Done1(140n+K, ts, fs, Con{Wa.Wasm.Frame{Cr.Cir.code.pops(0, Con{r0, rrest}, Cr.Cir.code.check_oom(lr0, oom, d, acc)), labels, _, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Con{cfr, rrest_fr}}, mem)
  dlift

def u.unwind.helper(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +code: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  rest: List<&2, Wa.Wasm.Frame>, +q: Nat, +vrest: List<&2, U32>, +mem: Wa.Wasm.Memory,
  +orest: List<&2, U32>, +regs: Nat, +d: Nat,
  eq: {1n+List.length(&2, U32, vrest) == q : Nat},
  hres60: N.Le(1n+List.length(&2, U32, orest), 60n),
  er: {results == 1n+List.length(&2, U32, orest) : Nat}, el: {List.length(&2, U32, locals) == regs : Nat}, hq60: N.Le(q, 60n),
  hoomc: u.OomCont(0, 0n, Con{0, orest}, d, regs, q, code), hlabs: u.InLabs(funcs, 0, 0n, Con{0, orest}, regs, d, labels),
  ih: u.Done1(u.mul140(List.length(&2, Wa.Wasm.Frame, rest)), ts, fs, u.push_ret(Con{0, orest}, rest), mem)) ->
  u.Done1(140n+u.mul140(List.length(&2, Wa.Wasm.Frame, rest)), ts, fs,
    Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, rest}, mem):
  match rest:
    case Nil{}: Empty.absurd(u.Done1(140n, ts, fs, Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, Con{0, vrest}), stack), locals}, Nil{}}, mem), u.done1.zero(ts, fs, Nil{}, mem, ih))
    case Con{+cfr, +rrest_fr}:
      (+r0, c1) = hoomc
      (+rrest, c2) = c1
      (+acc, c3) = c2
      (hr0, c4) = c3
      (hlof, c5) = c4
      (eqr, c6) = c5
      (htf, ecode) = c6
      u.unwind.helper.go(ts, fs, funcs, code, labels, results, stack, locals, cfr, rrest_fr, q, vrest, mem, orest, regs, d, r0, rrest, acc, eq, hres60, er, el, hq60, hr0, hlof, eqr, htf, ecode, hlabs, ih)

def u.unwind(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  callers: List<&2, Wa.Wasm.Frame>, +q: Nat, +vrest: List<&2, U32>, +mem: Wa.Wasm.Memory,
  eq: {1n+List.length(&2, U32, vrest) == q : Nat},
  hc: u.CallersInv(ts, funcs, callers, q)) ->
  u.Done1(u.mul140(List.length(&2, Wa.Wasm.Frame, callers)), ts, fs, u.push_ret(Con{0, vrest}, callers), mem):
  match callers:
    case Nil{}: Empty.absurd(u.Done1(0n, ts, fs, Nil{}, mem), hc)
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      match hc:
        case Inl{p}:
          (eq1, p1) = p
          (er, p2) = p1
          (el, p3) = p2
          (ecode, p4) = p3
          (hlabs, hcr) = p4
          u.unwind.make(ts, fs, funcs, code, labels, results, stack, locals, rest, q, vrest, mem, eq, eq1, er, el, ecode, hlabs,
            u.unwind(ts, fs, funcs, rest, 1n, Nil{}, mem, {==}, hcr))
        case Inr{h1}:
          match h1:
            case Inl{p}:
              (+regs, p1) = p
              (+d, p2) = p1
              (erest, p3) = p2
              (_, p4) = p3
              (er, p5) = p4
              (el, p6) = p5
              (hq60, p7) = p6
              (hoomc, p8) = p7
              (_, hlabs) = p8
              u.unwind.run(ts, fs, funcs, code, labels, results, stack, locals, rest, q, vrest, mem, regs, d, eq, erest, er, el, hq60, hoomc, hlabs)
            case Inr{p}:
              (+orest, p1) = p
              (+regs, p2) = p1
              (+d, p3) = p2
              (bk, p4) = p3
              (_, b1) = bk
              (_, b2) = b1
              (_, b3) = b2
              (_, hres60) = b3
              (er, p5) = p4
              (el, p6) = p5
              (hq60, p7) = p6
              (hoomc, p8) = p7
              (_, p9) = p8
              (hlabs, hcr) = p9
              u.unwind.helper(ts, fs, funcs, code, labels, results, stack, locals, rest, q, vrest, mem, orest, regs, d, eq, hres60, er, el, hq60, hoomc, hlabs,
                u.unwind(ts, fs, funcs, rest, 1n+List.length(&2, U32, orest), orest, mem, {==}, hcr))

# Refused memory_grow unwind
def u.grants.false(gs: List<&2, Bool>, e: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {List.get(&2, Bool, gs, 0n) == Some{False{}} : Maybe<&2, Bool>}:
  match gs:
    case Nil{}: Empty.absurd({None{} == Some{False{}} : Maybe<&2, Bool>}, N.true_ne_false(e))
    case Con{g, _}: Equal.cong(Bool, Maybe<&2, Bool>, z => Some{z}, g, False{}, e)

def u.is_grow(x: Wa.Wasm.Instr) -> Bool:
  match x:
    case Wa.Wasm.Instr.memory_grow{}: True{}
    case _: False{}

def u.head_is_grow(xs: List<&2, Wa.Wasm.Instr>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{x, _}: u.is_grow(x)

def u.block.ne.grow(bt: Wa.Wasm.Blocktype, body: List<&2, Wa.Wasm.Instr>, rest: List<&2, Wa.Wasm.Instr>,
  e: {Con{Wa.Wasm.Instr.memory_grow{}, rest} == [Wa.Wasm.Instr.block{bt, body}] : List<&2, Wa.Wasm.Instr>}) -> Empty:
  N.true_ne_false(Equal.cong(List<&2, Wa.Wasm.Instr>, Bool, z => u.head_is_grow(z), Con{Wa.Wasm.Instr.memory_grow{}, rest}, [Wa.Wasm.Instr.block{bt, body}], e))

def u.refuse.emit(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +fp: Nat, +regs: Nat, +d: Nat, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +delta: U32, +s: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +es0: {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
    Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : Wa.Wasm.Step},
  ec: {callers == Nil{} : List<&2, Wa.Wasm.Frame>}, +er: {results == 1n : Nat}, el: {List.length(&2, U32, locals) == 8n+regs : Nat},
  +b0: U32, +br_l: U32, hbr: {U32.to_nat(br_l) == 1n+d : Nat},
  erest: {rest == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
    Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}] : List<&2, Wa.Wasm.Instr>},
  hlabs: u.InLabs(funcs, 8, 8n, Nil{}, regs, d, labels)) ->
  u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
    Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}):
  +m2 = {Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B} : Wa.Wasm.Memory}
  +ohh = u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, d))
  +edrop0 = u.inlabs.outer.run(funcs, regs, d, labels, hlabs)
  +L1 = {Wa.Wasm.Label{0n, None{}, Nil{}, Nat.sub(List.length(&2, U32, s), 0n)} : Wa.Wasm.Label}
  +edrop = {(%Equal.sym(Nat, U32.to_nat(br_l), 1n+d, hbr) :
      {List.drop(&2, Wa.Wasm.Label, Con{L1, labels}, _) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], ohh}] : List<&2, Wa.Wasm.Label>}; edrop0) :
    {List.drop(&2, Wa.Wasm.Label, Con{L1, labels}, U32.to_nat(br_l)) == [Wa.Wasm.Label{0n, None{}, [Wa.Wasm.Instr.local_get{2}], ohh}] : List<&2, Wa.Wasm.Label>}}
  +d5 = u.exit.run(ts, fs, regs, br_l, Con{L1, labels}, s, locals, m2, ohh, el, edrop)
  +f4 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], labels, 1n, s, locals} : Wa.Wasm.Frame}
  +f3 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br_if{b0}, Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], labels, 1n, Con{0, s}, locals} : Wa.Wasm.Frame}
  +f2 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0}, Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], labels, 1n, Con{4294967295, Con{4294967295, s}}, locals} : Wa.Wasm.Frame}
  +f1 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0}, Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], labels, 1n, Con{4294967295, s}, locals} : Wa.Wasm.Frame}
  +d4 = u.done1.plus(5n, ts, fs, f4, Nil{}, m2, Wa.Wasm.Frame{[Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}], Con{L1, labels}, 1n, s, locals}, m2, {==}, d5)
  +d3 = u.done1.plus(6n, ts, fs, f3, Nil{}, m2, f4, m2, {==}, d4)
  +d2 = u.done1.plus(7n, ts, fs, f2, Nil{}, m2, f3, m2, {==}, d3)
  +d1 = u.done1.plus(8n, ts, fs, f1, Nil{}, m2, f2, m2, {==}, d2)
  +d1r = {(%Equal.sym(List<&2, Wa.Wasm.Instr>, rest,
      [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{b0},
       Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, [Wa.Wasm.Instr.const{1}, Wa.Wasm.Instr.local_set{2}, Wa.Wasm.Instr.br{br_l}]}], erest) :
      u.Done1(9n, ts, fs, [Wa.Wasm.Frame{_, labels, 1n, Con{4294967295, s}, locals}], m2);
    d1) : u.Done1(9n, ts, fs, [Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}], m2)}
  +es0a = {(%er : {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, _, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
      Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, _, Con{4294967295, s}, locals}, m2} : Wa.Wasm.Step}; es0) :
    {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, 1n, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
      Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, m2} : Wa.Wasm.Step}}
  +d0 = u.done1.plus(9n, ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, 1n, Con{delta, s}, locals}, Nil{}, Wa.Wasm.Memory{p, lim, gs, B},
    Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, m2, es0a, d1r)
  +h10 = N.le_trans(10n, 141n, u.Fuel(1n+fp, 1n), Unit{}, N.le_add_r(141n, Nat.add(u.mul141(fp), 140n)))
  +dlift = u.done1.le(10n, u.Fuel(1n+fp, 1n), ts, fs, [Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, 1n, Con{delta, s}, locals}], Wa.Wasm.Memory{p, lim, gs, B}, h10, d0)
  %Equal.sym(List<&2, Wa.Wasm.Frame>, callers, Nil{}, ec) :
    u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, _)), ts, fs, Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, _}, Wa.Wasm.Memory{p, lim, gs, B})
  %Equal.sym(Nat, results, 1n, er) :
    u.Done1(u.Fuel(1n+fp, 1n), ts, fs, [Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, _, Con{delta, s}, locals}], Wa.Wasm.Memory{p, lim, gs, B})
  dlift

def u.refuse.alloc(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +fp: Nat, +d: Nat, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +delta: U32, +s: List<&2, U32>, +locals: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +es0: {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
    Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : Wa.Wasm.Step},
  +er: {results == 1n : Nat}, hc: u.CallersInv(ts, funcs, callers, 1n), ed1: {d == 1n : Nat},
  erest: {rest == [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0},
    Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}] : List<&2, Wa.Wasm.Instr>},
  hlabs: u.FnAllocLabs(d, labels)) ->
  u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
    Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}):
  match callers:
    case Nil{}: Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n), ts, fs, [Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}], Wa.Wasm.Memory{p, lim, gs, B}), hc)
    case Con{+cfr, +rrest}:
      +m2 = {Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B} : Wa.Wasm.Memory}
      +K = u.mul140(1n+List.length(&2, Wa.Wasm.Frame, rrest))
      +hl1 = {(%ed1 : u.FnAllocLabs(_, labels); hlabs) : u.FnAllocLabs(1n, labels)}
      +hh = u.lab.h(List.drop(&2, Wa.Wasm.Label, labels, 1n))
      +edrop = u.fn_alloc.outer(labels, hl1)
      +ih = u.unwind(ts, fs, funcs, Con{cfr, rrest}, 1n, Nil{}, m2, {==}, hc)
      +tail_s = List.drop(&2, U32, Con{0, s}, Nat.sub(1n+List.length(&2, U32, s), hh))
      +kept = List.append(&2, U32, [0], tail_s)
      +f1 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{4294967295, s}, locals} : Wa.Wasm.Frame}
      +f2 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{4294967295, Con{4294967295, s}}, locals} : Wa.Wasm.Frame}
      +f3 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, s}, locals} : Wa.Wasm.Frame}
      +f4 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], labels, 1n, s, locals} : Wa.Wasm.Frame}
      +f5 = {Wa.Wasm.Frame{[Wa.Wasm.Instr.br{1}], labels, 1n, Con{0, s}, locals} : Wa.Wasm.Frame}
      +f6 = {Wa.Wasm.Frame{Nil{}, Nil{}, 1n, kept, locals} : Wa.Wasm.Frame}
      +es5 = {(%Equal.sym(List<&2, Wa.Wasm.Label>, List.drop(&2, Wa.Wasm.Label, labels, 1n), [Wa.Wasm.Label{1n, None{}, Nil{}, hh}], edrop) :
          {Wa.Wasm.step.br(_, 1n, Con{0, s}, locals, m2) == Wa.Wasm.Step.next{f6, m2} : Wa.Wasm.Step};
        %Equal.sym(List<&2, U32>, List.take(&2, U32, s, 0n), Nil{}, u.take0(s)) :
          {Wa.Wasm.Step.next{Wa.Wasm.Frame{Nil{}, Nil{}, 1n, Con{0, List.append(&2, U32, _, tail_s)}, locals}, m2} == Wa.Wasm.Step.next{f6, m2} : Wa.Wasm.Step}; {==}) :
        {Wa.Wasm.step(ts, fs, f5, m2) == Wa.Wasm.Step.next{f6, m2} : Wa.Wasm.Step}}
      +es6 = {(%Equal.sym(List<&2, U32>, List.take(&2, U32, tail_s, 0n), Nil{}, u.take0(tail_s)) :
          {Wa.Wasm.Step.done{List.reverse.go(&2, U32, _, [0]), m2} == Wa.Wasm.Step.done{[0], m2} : Wa.Wasm.Step}; {==}) :
        {Wa.Wasm.step(ts, fs, f6, m2) == Wa.Wasm.Step.done{[0], m2} : Wa.Wasm.Step}}
      +d6 = u.done1.ret(K, ts, fs, f6, cfr, rrest, m2, [0], m2, es6, ih)
      +d5 = u.done1.plus(1n+K, ts, fs, f5, Con{cfr, rrest}, m2, f6, m2, es5, d6)
      +d4 = u.done1.plus(2n+K, ts, fs, f4, Con{cfr, rrest}, m2, f5, m2, {==}, d5)
      +d3 = u.done1.plus(3n+K, ts, fs, f3, Con{cfr, rrest}, m2, f4, m2, {==}, d4)
      +d2 = u.done1.plus(4n+K, ts, fs, f2, Con{cfr, rrest}, m2, f3, m2, {==}, d3)
      +d1 = u.done1.plus(5n+K, ts, fs, f1, Con{cfr, rrest}, m2, f2, m2, {==}, d2)
      +d1r = {(%Equal.sym(List<&2, Wa.Wasm.Instr>, rest,
          [Wa.Wasm.Instr.const{4294967295}, Wa.Wasm.Instr.op{Wa.Wasm.Op.ne{}}, Wa.Wasm.Instr.br_if{0}, Wa.Wasm.Instr.const{0}, Wa.Wasm.Instr.br{1}], erest) :
          u.Done1(6n+K, ts, fs, Con{Wa.Wasm.Frame{_, labels, 1n, Con{4294967295, s}, locals}, Con{cfr, rrest}}, m2);
        d1) : u.Done1(6n+K, ts, fs, Con{Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, Con{cfr, rrest}}, m2)}
      +es0a = {(%er : {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, _, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
          Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, _, Con{4294967295, s}, locals}, m2} : Wa.Wasm.Step}; es0) :
        {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, 1n, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
          Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, m2} : Wa.Wasm.Step}}
      +d0 = u.done1.plus(6n+K, ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, 1n, Con{delta, s}, locals}, Con{cfr, rrest}, Wa.Wasm.Memory{p, lim, gs, B},
        Wa.Wasm.Frame{rest, labels, 1n, Con{4294967295, s}, locals}, m2, es0a, d1r)
      +h7 = N.le_trans(7n+K, 140n+K, u.Fuel(1n+fp, 2n+List.length(&2, Wa.Wasm.Frame, rrest)),
        Z.le.add_r(7n, 140n, K, Unit{}),
        N.le_add_l(u.mul141(1n+fp), 140n+K))
      +dlift = u.done1.le(7n+K, u.Fuel(1n+fp, 2n+List.length(&2, Wa.Wasm.Frame, rrest)), ts, fs,
        Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, 1n, Con{delta, s}, locals}, Con{cfr, rrest}}, Wa.Wasm.Memory{p, lim, gs, B}, h7, d0)
      %Equal.sym(Nat, results, 1n, er) :
        u.Done1(u.Fuel(1n+fp, 2n+List.length(&2, Wa.Wasm.Frame, rrest)), ts, fs, Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, _, Con{delta, s}, locals}, Con{cfr, rrest}}, Wa.Wasm.Memory{p, lim, gs, B})
      dlift

def u.refuse.go(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +fp: Nat, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +delta: U32, +s: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +es0: {Wa.Wasm.step(ts, fs, Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, Wa.Wasm.Memory{p, lim, gs, B}) ==
    Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : Wa.Wasm.Step},
  inv: u.FullInv(ts, funcs, Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers})) ->
  u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
    Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}):
  match inv:
    case Inl{q}:
      (hng, _) = q
      Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
        Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}), hng)
    case Inr{q}:
      (_, hf) = q
      match hf:
        case Inl{r}:
          (_, r1) = r
          (_, r2) = r1
          (_, r3) = r2
          (_, r4) = r3
          (_, hrp) = r4
          Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
            Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}), hrp)
        case Inr{hf1}:
          match hf1:
            case Inl{r}:
              (+regs, r1) = r
              (ec, hb) = r1
              (_, b1) = hb
              (er, b2) = b1
              (el, b3) = b2
              (_, b4) = b3
              match b4:
                case Inr{e}:
                  (+bt, e1) = e
                  (+bd, e2) = e1
                  (_, e3) = e2
                  (ecode, _) = e3
                  Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
                    Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}),
                    u.block.ne.grow(bt, bd, rest, ecode))
                case Inl{e}:
                  (+d, e1) = e
                  (hcok, hlabs) = e1
                  (_, c1) = hcok
                  (_, c2) = c1
                  (+b0, c3) = c2
                  (+br_l, c4) = c3
                  (hbr, erest) = c4
                  u.refuse.emit(ts, fs, funcs, fp, regs, d, rest, labels, results, delta, s, locals, callers, p, lim, gs, B, es0, ec, er, el, b0, br_l, hbr, erest, hlabs)
            case Inr{hf2}:
              match hf2:
                case Inl{r}:
                  (+orest, r1) = r
                  (_, r2) = r1
                  (hb, _) = r2
                  (_, b1) = hb
                  (_, b2) = b1
                  (_, b3) = b2
                  (_, b4) = b3
                  match b4:
                    case Inr{e}:
                      (+bt, e1) = e
                      (+bd, e2) = e1
                      (_, e3) = e2
                      (ecode, _) = e3
                      Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
                        Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}),
                        u.block.ne.grow(bt, bd, rest, ecode))
                    case Inl{e}:
                      (_, e1) = e
                      (hcok, _) = e1
                      (_, c1) = hcok
                      (eoom, _) = c1
                      Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
                        Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}),
                        N.false_ne_true(Equal.cong(List<&2, U32>, Bool, z => List.is_empty(&2, U32, z), Con{0, orest}, Nil{}, eoom)))
                case Inr{hf3}:
                  match hf3:
                    case Inl{r}:
                      (_, r1) = r
                      (_, r2) = r1
                      (_, r3) = r2
                      match r3:
                        case Inl{e}:
                          (_, ecode) = e
                          Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
                            Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}),
                            u.block.ne.grow(Wa.Wasm.Blocktype.i32{}, u.fn_make.body(), rest, ecode))
                        case Inr{e}:
                          (_, e1) = e
                          (hcode, _) = e1
                          Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
                            Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}), hcode)
                    case Inr{r}:
                      (er, r1) = r
                      (hc, r2) = r1
                      match r2:
                        case Inl{e}:
                          (_, ecode) = e
                          Empty.absurd(u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs,
                            Con{Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals}, callers}, Wa.Wasm.Memory{p, lim, gs, B}),
                            u.block.ne.grow(Wa.Wasm.Blocktype.i32{}, u.fn_alloc.body(), rest, ecode))
                        case Inr{e}:
                          (+d, e1) = e
                          (hcode, hlabs) = e1
                          (ed1, erest) = hcode
                          u.refuse.alloc(ts, fs, funcs, fp, d, rest, labels, results, delta, s, locals, callers, p, lim, gs, B, es0, er, hc, ed1, erest, hlabs)

def u.refuse.efr(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +fp: Nat, +fr: Wa.Wasm.Frame, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +delta: U32, +s: List<&2, U32>, +locals: List<&2, U32>, +callers: List<&2, Wa.Wasm.Frame>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +efr: {fr == Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals} : Wa.Wasm.Frame},
  egr: {Wa.Wasm.grants(gs) == False{} : Bool},
  es0: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) ==
    Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : Wa.Wasm.Step},
  inv: u.FullInv(ts, funcs, Con{fr, callers})) ->
  S.P2({List.get(&2, Bool, gs, 0n) == Some{False{}} : Maybe<&2, Bool>},
    u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs, Con{fr, callers}, Wa.Wasm.Memory{p, lim, gs, B})):
  +f0 = {Wa.Wasm.Frame{Con{Wa.Wasm.Instr.memory_grow{}, rest}, labels, results, Con{delta, s}, locals} : Wa.Wasm.Frame}
  +inv0 = {(%efr : u.FullInv(ts, funcs, Con{_, callers}); inv) : u.FullInv(ts, funcs, Con{f0, callers})}
  +es0a = {(%efr : {Wa.Wasm.step(ts, fs, _, Wa.Wasm.Memory{p, lim, gs, B}) ==
      Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : Wa.Wasm.Step}; es0) :
    {Wa.Wasm.step(ts, fs, f0, Wa.Wasm.Memory{p, lim, gs, B}) ==
      Wa.Wasm.Step.next{Wa.Wasm.Frame{rest, labels, results, Con{4294967295, s}, locals}, Wa.Wasm.Memory{p, lim, S.Drop(1n, gs), B}} : Wa.Wasm.Step}}
  %Equal.sym(Wa.Wasm.Frame, fr, f0, efr) :
    S.P2({List.get(&2, Bool, gs, 0n) == Some{False{}} : Maybe<&2, Bool>},
      u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs, Con{_, callers}, Wa.Wasm.Memory{p, lim, gs, B}))
  (u.grants.false(gs, egr), u.refuse.go(ts, fs, funcs, fp, rest, labels, results, delta, s, locals, callers, p, lim, gs, B, es0a, inv0))

def u.refuse(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +funcs: List<&2, Cr.Cir.Func>,
  +fp: Nat, +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  href: u.Refused(fr, p, lim, gs, B, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B})),
  inv: u.FullInv(ts, funcs, Con{fr, callers})) ->
  S.P2({List.get(&2, Bool, gs, 0n) == Some{False{}} : Maybe<&2, Bool>},
    u.Done1(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs, Con{fr, callers}, Wa.Wasm.Memory{p, lim, gs, B})):
  (+rest, h1) = href
  (+labels, h2) = h1
  (+results, h3) = h2
  (+delta, h4) = h3
  (+s, h5) = h4
  (+locals, h6) = h5
  (efr, h7) = h6
  (egr, es0) = h7
  u.refuse.efr(ts, fs, funcs, fp, fr, rest, labels, results, delta, s, locals, callers, p, lim, gs, B, efr, egr, es0, inv)

# Memory limit preservation for a single Wasm.step
def u.StepLim(+lim: U32, st: Wa.Wasm.Step) -> Data:
  match st:
    case Wa.Wasm.Step.next{_, Wa.Wasm.Memory{_, l1, _, _}}: {l1 == lim : U32}
    case Wa.Wasm.Step.call{_, _, Wa.Wasm.Memory{_, l1, _, _}}: {l1 == lim : U32}
    case Wa.Wasm.Step.done{_, Wa.Wasm.Memory{_, l1, _, _}}: {l1 == lim : U32}
    case Wa.Wasm.Step.trap{Wa.Wasm.Memory{_, l1, _, _}}: {l1 == lim : U32}

def u.step.lim.peeked(r: Wa.Wasm.Peek<U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>) ->
  u.StepLim(lim, Wa.Wasm.step.peeked(r, p, lim, gs, rest, labels, results, s, locals)):
  match r: case Wa.Wasm.Peek{_, _}: {==}

def u.step.lim.loaded(ok: Bool, +wide: Bool, +ea: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.loaded(ok, wide, ea, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match ok:
    case False{}: {==}
    case True{}: u.step.lim.peeked(Wa.Wasm.load.of(wide, B, ea), p, lim, gs, rest, labels, results, s, locals)

def u.step.lim.stored(ok: Bool, +wide: Bool, +ea: U32, +v: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>,
  +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.stored(ok, wide, ea, v, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match ok: case False{}: {==} case True{}: {==}

def u.step.lim.grown(ok: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>) ->
  u.StepLim(lim, Wa.Wasm.step.grown(ok, p, n, lim, gs, B, rest, labels, results, s, locals)):
  match ok: case True{}: {==} case False{}: {==}

def u.step.lim.within(in: Bool, +p: U32, +n: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +s: List<&2, U32>, +locals: List<&2, U32>) ->
  u.StepLim(lim, Wa.Wasm.step.within(in, p, n, lim, gs, B, rest, labels, results, s, locals)):
  match in:
    case True{}: u.step.lim.grown(Wa.Wasm.grants(gs), p, n, lim, List.drop(&2, Bool, gs, 1n), B, rest, labels, results, s, locals)
    case False{}: {==}

def u.step.lim.block(t: Maybe<&2, Wa.Wasm.Type>, +lp: Maybe<&2, List<&2, Wa.Wasm.Instr>>, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.block(t, lp, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match t: case None{}: {==} case Some{Wa.Wasm.Type{_, _}}: {==}

def u.step.lim.br(ls: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.br(ls, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match ls:
    case Nil{}: {==}
    case Con{Wa.Wasm.Label{_, lp, _, _}, _}:
      match lp: case None{}: {==} case Some{_}: {==}

def u.step.lim.br_if(z: Bool, +l: U32, +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat,
  +s: List<&2, U32>, +locals: List<&2, U32>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.br_if.if(z, l, rest, labels, results, s, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match z:
    case True{}: {==}
    case False{}: u.step.lim.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, s, locals, p, lim, gs, B)

def u.step.lim.call.of(t: Maybe<&2, Wa.Wasm.Type>, +n: Nat, +body: List<&2, Wa.Wasm.Instr>,
  +rest: List<&2, Wa.Wasm.Instr>, +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.call.of(t, n, body, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match t: case None{}: {==} case Some{Wa.Wasm.Type{_, _}}: {==}

def u.step.lim.call(+ts: List<&2, Wa.Wasm.Type>, f: Maybe<&2, Wa.Wasm.Func>, +rest: List<&2, Wa.Wasm.Instr>,
  +labels: List<&2, Wa.Wasm.Label>, +results: Nat, +stack: List<&2, U32>, +locals: List<&2, U32>,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step.call(ts, f, rest, labels, results, stack, locals, Wa.Wasm.Memory{p, lim, gs, B})):
  match f:
    case None{}: {==}
    case Some{Wa.Wasm.Func{tx, n, body}}: u.step.lim.call.of(Wa.Wasm.type.at(ts, tx), n, body, rest, labels, results, stack, locals, p, lim, gs, B)

def u.step.lim(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  u.StepLim(lim, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B})):
  match fr:
    case Wa.Wasm.Frame{code, +labels, +results, +stack, +locals}:
      match code:
        case Nil{}:
          match labels:
            case Nil{}: {==}
            case Con{Wa.Wasm.Label{_, _, _, _}, _}: {==}
        case Con{x, +rest}:
          match x:
            case Wa.Wasm.Instr.const{_}: {==}
            case Wa.Wasm.Instr.local_get{_}: {==}
            case Wa.Wasm.Instr.memory_size{}: {==}
            case Wa.Wasm.Instr.local_set{_}:
              match stack: case Nil{}: {==} case Con{_, _}: {==}
            case Wa.Wasm.Instr.local_tee{_}:
              match stack: case Nil{}: {==} case Con{_, _}: {==}
            case Wa.Wasm.Instr.op{_}:
              match stack: case Nil{}: {==} case Con{_, Nil{}}: {==} case Con{_, Con{_, _}}: {==}
            case Wa.Wasm.Instr.eqz{}:
              match stack: case Nil{}: {==} case Con{_, _}: {==}
            case Wa.Wasm.Instr.load{+o}:
              match stack: case Nil{}: {==} case Con{+a, +s}: u.step.lim.loaded(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), rest, labels, results, s, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.load8_u{+o}:
              match stack: case Nil{}: {==} case Con{+a, +s}: u.step.lim.loaded(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), rest, labels, results, s, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.store{+o}:
              match stack: case Nil{}: {==} case Con{_, Nil{}}: {==} case Con{+v, Con{+a, +s}}: u.step.lim.stored(Wa.Wasm.inside(p, a, o, 4), True{}, U32.add(a, o), v, rest, labels, results, s, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.store8{+o}:
              match stack: case Nil{}: {==} case Con{_, Nil{}}: {==} case Con{+v, Con{+a, +s}}: u.step.lim.stored(Wa.Wasm.inside(p, a, o, 1), False{}, U32.add(a, o), v, rest, labels, results, s, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.memory_grow{}:
              match stack: case Nil{}: {==} case Con{+d, +s}: u.step.lim.within(U32.is_ge(U32.add(p, d), p) && U32.is_le(U32.add(p, d), lim), p, U32.add(p, d), lim, gs, B, rest, labels, results, s, locals)
            case Wa.Wasm.Instr.block{+bt, +body}: u.step.lim.block(Wa.Wasm.blocktype(ts, bt), None{}, body, rest, labels, results, stack, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.loop{+bt, +body}: u.step.lim.block(Wa.Wasm.blocktype(ts, bt), Some{body}, body, rest, labels, results, stack, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.br{+l}: u.step.lim.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.br_if{+l}:
              match stack: case Nil{}: {==} case Con{+c, +s}: u.step.lim.br_if(U32.is_zero(c), l, rest, labels, results, s, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.br_table{+ls, +d}:
              match stack: case Nil{}: {==} case Con{+i, +s}: u.step.lim.br(List.drop(&2, Wa.Wasm.Label, labels, U32.to_nat(Wa.Wasm.br_table.target(ls, i, d))), results, s, locals, p, lim, gs, B)
            case Wa.Wasm.Instr.call{+idx}: u.step.lim.call(ts, Wa.Wasm.func.at(fs, idx), rest, labels, results, stack, locals, p, lim, gs, B)

def u.step.lim.next(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +f1: Wa.Wasm.Frame, +p1: U32, +l1: U32, +g1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  es: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.next{f1, Wa.Wasm.Memory{p1, l1, g1, B1}} : Wa.Wasm.Step}) -> {l1 == lim : U32}:
  %es : u.StepLim(lim, _)
  u.step.lim(ts, fs, fr, p, lim, gs, B)

def u.step.lim.call.eq(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +c1: Wa.Wasm.Frame, +c2: Wa.Wasm.Frame, +p1: U32, +l1: U32, +g1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  es: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.call{c1, c2, Wa.Wasm.Memory{p1, l1, g1, B1}} : Wa.Wasm.Step}) -> {l1 == lim : U32}:
  %es : u.StepLim(lim, _)
  u.step.lim(ts, fs, fr, p, lim, gs, B)

def u.step.lim.done(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fr: Wa.Wasm.Frame,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes, +rs1: List<&2, U32>, +p1: U32, +l1: U32, +g1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  es: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}} : Wa.Wasm.Step}) -> {l1 == lim : U32}:
  %es : u.StepLim(lim, _)
  u.step.lim(ts, fs, fr, p, lim, gs, B)

# Multi-frame uniform-fuel lockstep: u.Lock and u.lockstep
def u.Lock(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +frames: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes) -> Data:
  S.OR(
    S.EX(k => S.EX(n => {Wa.Wasm.call.go(F, ts, fs, frames, Wa.Wasm.Memory{p, lim, gs, B}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n} : Wa.Wasm.Call})),
    S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      u.Done1(F, ts, fs, frames, Wa.Wasm.Memory{p, lim, gs, B}))))

def u.lock.le(+F1: Nat, +F2: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +frames: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes,
  h: N.Le(F1, F2), lk: u.Lock(F1, ts, fs, frames, p, lim, gs, B, rs, p2, B2)) ->
  u.Lock(F2, ts, fs, frames, p, lim, gs, B, rs, p2, B2):
  match lk:
    case Inl{r}:
      (+k, r1) = r
      (+n, e) = r1
      Inl{(k, (n, u.go.le(F1, F2, ts, fs, frames, Wa.Wasm.Memory{p, lim, gs, B}, rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n, h, e)))}
    case Inr{r}:
      (+k, r1) = r
      (hg, d1) = r1
      Inr{(k, (hg, u.done1.le(F1, F2, ts, fs, frames, Wa.Wasm.Memory{p, lim, gs, B}, h, d1)))}

def u.lock.shift(+F: Nat, +k0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +frames: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes,
  lk: u.Lock(F, ts, fs, frames, p, lim, S.Drop(k0, gs), B, rs, p2, B2)) ->
  S.OR(
    S.EX(k => S.EX(n => {Wa.Wasm.call.go(F, ts, fs, frames, Wa.Wasm.Memory{p, lim, S.Drop(k0, gs), B}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n} : Wa.Wasm.Call})),
    S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      u.Done1(F, ts, fs, frames, Wa.Wasm.Memory{p, lim, S.Drop(k0, gs), B})))):
  match lk:
    case Inl{r}:
      (+k1, r1) = r
      (+n, e) = r1
      Inl{(Nat.add(k0, k1), (n,
        Equal.trans(Wa.Wasm.Call, Wa.Wasm.call.go(F, ts, fs, frames, Wa.Wasm.Memory{p, lim, S.Drop(k0, gs), B}),
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k1, S.Drop(k0, gs)), B2}, n},
          Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(Nat.add(k0, k1), gs), B2}, n}, e,
          Equal.cong(List<&2, Bool>, Wa.Wasm.Call, z => Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, z, B2}, n},
            S.Drop(k1, S.Drop(k0, gs)), S.Drop(Nat.add(k0, k1), gs),
            Equal.sym(List<&2, Bool>, S.Drop(Nat.add(k0, k1), gs), S.Drop(k1, S.Drop(k0, gs)), S.drop.add(k0, gs, k1))))))}
    case Inr{r}:
      (+k1, r1) = r
      (hg, d1) = r1
      Inr{(Nat.add(k0, k1), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k0, k1)), List.get(&2, Bool, S.Drop(k0, gs), k1), Some{False{}}, S.get.add(k0, gs, k1), hg), d1))}

def u.call.plus.done(c: Wa.Wasm.Call, +rs: List<&2, U32>, +m: Wa.Wasm.Memory, +n: Nat,
  +e: {Wa.Wasm.call.plus(c) == Wa.Wasm.Call.done{rs, m, n} : Wa.Wasm.Call}) ->
  {c == Wa.Wasm.Call.done{rs, m, u.pred(n)} : Wa.Wasm.Call}:
  match c:
    case Wa.Wasm.Call.done{+rs1, +m1, +k}:
      +ers = Equal.cong(Wa.Wasm.Call, List<&2, U32>, z => u.done.rs(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e)
      +ek = Equal.cong(Nat, Nat, z => u.pred(z), 1n+k, n, Equal.cong(Wa.Wasm.Call, Nat, z => u.done.steps(z), Wa.Wasm.Call.done{rs1, m1, 1n+k}, Wa.Wasm.Call.done{rs, m, n}, e))
      %Equal.sym(List<&2, U32>, rs1, rs, ers) : {Wa.Wasm.Call.done{_, m1, k} == Wa.Wasm.Call.done{rs, m, u.pred(n)} : Wa.Wasm.Call}
      %Equal.sym(Wa.Wasm.Memory, m1, m, em) : {Wa.Wasm.Call.done{rs, _, k} == Wa.Wasm.Call.done{rs, m, u.pred(n)} : Wa.Wasm.Call}
      %Equal.sym(Nat, k, u.pred(n), ek) : {Wa.Wasm.Call.done{rs, m, _} == Wa.Wasm.Call.done{rs, m, u.pred(n)} : Wa.Wasm.Call}
      {==}
    case Wa.Wasm.Call.trap{+m1}:
      Empty.absurd({Wa.Wasm.Call.trap{m1} == Wa.Wasm.Call.done{rs, m, u.pred(n)} : Wa.Wasm.Call}, u.call.done.inj(Wa.Wasm.Call.trap{m1}, rs, m, n, e))
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd({Wa.Wasm.Call.not_done{} == Wa.Wasm.Call.done{rs, m, u.pred(n)} : Wa.Wasm.Call}, u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, m, n, e))

def u.lock.done.nil(+F: Nat, +k0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat,
  +rs1: List<&2, U32>, +p1: U32, +l1: U32, +g1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  es0: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}} : Wa.Wasm.Step},
  esg: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  e0: {Wa.Wasm.call.stepped(Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), Nil{}, frs => m => Wa.Wasm.call.go(F, ts, fs, frs, m)) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}, +F2: Nat) ->
  u.Lock(1n+F2, ts, fs, [fr], p, lim, gs, B, rs, p2, B2):
  +ed = {(%es0 : {Wa.Wasm.call.stepped(_, Nil{}, frs => m => Wa.Wasm.call.go(F, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e0) :
    {Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}, 1n} == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
  +ers = Equal.cong(Wa.Wasm.Call, List<&2, U32>, z => u.done.rs(z), Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0}, ed)
  +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z), Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0}, ed)
  +ep = Equal.cong(Wa.Wasm.Memory, U32, z => u.mem.p(z), Wa.Wasm.Memory{p1, l1, g1, B1}, Wa.Wasm.Memory{p2, lim, [], B2}, em)
  +el = Equal.cong(Wa.Wasm.Memory, U32, z => u.mem.lim(z), Wa.Wasm.Memory{p1, l1, g1, B1}, Wa.Wasm.Memory{p2, lim, [], B2}, em)
  +eB = Equal.cong(Wa.Wasm.Memory, Wa.Wasm.Bytes, z => u.mem.B(z), Wa.Wasm.Memory{p1, l1, g1, B1}, Wa.Wasm.Memory{p2, lim, [], B2}, em)
  Inl{(k0, (1n,
    (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}), Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, S.Drop(k0, gs), B1}}, esg) :
      {Wa.Wasm.call.stepped(_, Nil{}, frs => m => Wa.Wasm.call.go(F2, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), B2}, 1n} : Wa.Wasm.Call};
     %Equal.sym(List<&2, U32>, rs1, rs, ers) : {Wa.Wasm.Call.done{_, Wa.Wasm.Memory{p1, l1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), B2}, 1n} : Wa.Wasm.Call};
     %Equal.sym(U32, p1, p2, ep) : {Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{_, l1, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), B2}, 1n} : Wa.Wasm.Call};
     %Equal.sym(U32, l1, lim, el) : {Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, _, S.Drop(k0, gs), B1}, 1n} == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), B2}, 1n} : Wa.Wasm.Call};
     %Equal.sym(Wa.Wasm.Bytes, B1, B2, eB) : {Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), _}, 1n} == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k0, gs), B2}, 1n} : Wa.Wasm.Call};
     {==})))}

def u.lock.wrap.next(+Frest: Nat, +k0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +f1: Wa.Wasm.Frame, +p1: U32, +B1: Wa.Wasm.Bytes, +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes,
  esg: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.next{f1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  lk: S.OR(
    S.EX(k => S.EX(n => {Wa.Wasm.call.go(Frest, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n} : Wa.Wasm.Call})),
    S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      u.Done1(Frest, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}))))) ->
  u.Lock(1n+Frest, ts, fs, Con{fr, callers}, p, lim, gs, B, rs, p2, B2):
  match lk:
    case Inl{r}:
      (+k, r1) = r
      (+n, e) = r1
      Inl{(k, (1n+n,
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}), Wa.Wasm.Step.next{f1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}}, esg) :
          {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(Frest, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, 1n+n} : Wa.Wasm.Call};
         Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
           Wa.Wasm.call.go(Frest, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}),
           Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n}, e))))}
    case Inr{r}:
      (+k, r1) = r
      (hg, d1) = r1
      Inr{(k, (hg, u.done1.plus(Frest, ts, fs, fr, callers, Wa.Wasm.Memory{p, lim, gs, B}, f1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}, esg, d1)))}

def u.lock.wrap.call(+Frest: Nat, +k0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +callee: Wa.Wasm.Frame, +caller: Wa.Wasm.Frame, +p1: U32, +B1: Wa.Wasm.Bytes, +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes,
  esg: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  lk: S.OR(
    S.EX(k => S.EX(n => {Wa.Wasm.call.go(Frest, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n} : Wa.Wasm.Call})),
    S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      u.Done1(Frest, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}))))) ->
  u.Lock(1n+Frest, ts, fs, Con{fr, callers}, p, lim, gs, B, rs, p2, B2):
  match lk:
    case Inl{r}:
      (+k, r1) = r
      (+n, e) = r1
      Inl{(k, (1n+n,
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}), Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}}, esg) :
          {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(Frest, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, 1n+n} : Wa.Wasm.Call};
         Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
           Wa.Wasm.call.go(Frest, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}),
           Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n}, e))))}
    case Inr{r}:
      (+k, r1) = r
      (hg, d1) = r1
      (+mm, d2) = d1
      (+n, e) = d2
      Inr{(k, (hg, (mm, (1n+n,
        (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}), Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}}, esg) :
          {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(Frest, ts, fs, frs, m)) == Wa.Wasm.Call.done{[1], mm, 1n+n} : Wa.Wasm.Call};
         Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
           Wa.Wasm.call.go(Frest, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}),
           Wa.Wasm.Call.done{[1], mm, n}, e))))))}

def u.lock.wrap.ret(+Frest: Nat, +k0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, cfr: Wa.Wasm.Frame, +crest: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs1: List<&2, U32>, +p1: U32, +B1: Wa.Wasm.Bytes, +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes,
  esg: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  lk: S.OR(
    S.EX(k => S.EX(n => {Wa.Wasm.call.go(Frest, ts, fs, u.push_ret(rs1, Con{cfr, crest}), Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n} : Wa.Wasm.Call})),
    S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
      u.Done1(Frest, ts, fs, u.push_ret(rs1, Con{cfr, crest}), Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}))))) ->
  u.Lock(1n+Frest, ts, fs, Con{fr, Con{cfr, crest}}, p, lim, gs, B, rs, p2, B2):
  match cfr:
    case Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}:
      match lk:
        case Inl{r}:
          (+k, r1) = r
          (+n, e) = r1
          +cfr2 = {Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs1), stack), locals} : Wa.Wasm.Frame}
          Inl{(k, (1n+n,
            (%Equal.sym(Wa.Wasm.Step, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}), Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}}, esg) :
              {Wa.Wasm.call.stepped(_, Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, crest}, frs => m => Wa.Wasm.call.go(Frest, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, 1n+n} : Wa.Wasm.Call};
             Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z),
               Wa.Wasm.call.go(Frest, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}),
               Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(k, gs), B2}, n}, e))))}
        case Inr{r}:
          (+k, r1) = r
          (hg, d1) = r1
          Inr{(k, (hg, u.done1.ret(Frest, ts, fs, fr, Wa.Wasm.Frame{code, labels, results, stack, locals}, crest, Wa.Wasm.Memory{p, lim, gs, B}, rs1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}, esg, d1)))}

def u.lock.step_done(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B0: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +fp: Nat, +fr: Wa.Wasm.Frame, callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat, +k0: Nat,
  +rs1: List<&2, U32>, +p1: U32, +l1: U32, +g1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  +es0: {Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}} : Wa.Wasm.Step},
  eg1: {g1 == Nil{} : List<&2, Bool>},
  esg: {Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, S.Drop(k0, gs), B1}} : Wa.Wasm.Step},
  inv: u.FullInv(M.mod.with.ts(funcs), funcs, Con{fr, callers}),
  e0: {Wa.Wasm.call.go(1n+fp, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Con{fr, callers}, Wa.Wasm.Memory{p, lim, [], B}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call},
  ih: @frames1: List<&2, Wa.Wasm.Frame> -> @p1: U32 -> @lim1: U32 -> @gs1: List<&2, Bool> -> @B1: Wa.Wasm.Bytes -> @n1: Nat ->
    u.FullInv(M.mod.with.ts(funcs), funcs, frames1) ->
    {Wa.Wasm.call.go(fp, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames1, Wa.Wasm.Memory{p1, lim1, [], B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim1, [], B2}, n1} : Wa.Wasm.Call} ->
    u.Lock(u.Fuel(fp, List.length(&2, Wa.Wasm.Frame, frames1)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames1, p1, lim1, gs1, B1, rs, p2, B2)) ->
  u.Lock(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Con{fr, callers}, p, lim, gs, B, rs, p2, B2):
  match callers:
    case Nil{}:
      u.lock.done.nil(fp, k0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, p, lim, gs, B, rs, p2, B2, n0, rs1, p1, l1, g1, B1, es0, esg, e0, 140n+u.Fuel(fp, 1n))
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +crest}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +cfr = {Wa.Wasm.Frame{code, labels, results, stack, locals} : Wa.Wasm.Frame}
      +cfr2 = {Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs1), stack), locals} : Wa.Wasm.Frame}
      +e1_plus = {(%es0 : {Wa.Wasm.call.stepped(_, Con{cfr, crest}, frs => m => Wa.Wasm.call.go(fp, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, l1, g1, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +e1_nil = {(%eg1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, l1, _, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e1_plus) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, l1, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +el1 = u.step.lim.done(ts, fs, fr, p, lim, [], B, rs1, p1, l1, g1, B1, es0)
      +e1_lim = {(%el1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, _, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e1_nil) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, lim, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +e1 = u.call.plus.done(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, lim, [], B1}), rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0, e1_lim)
      +inv1 = {(%es0 : u.StepPres(ts, funcs, Con{cfr, crest}, _); u.full.step_inv(prog, regs, funcs, k, M, MD, B0, mok, fr, Con{cfr, crest}, Wa.Wasm.Memory{p, lim, [], B}, inv)) :
        u.FullInv(ts, funcs, Con{cfr2, crest})}
      +lk0 = ih(Con{cfr2, crest}, p1, lim, S.Drop(k0, gs), B1, u.pred(n0), inv1, e1)
      +Frest = {140n+u.Fuel(fp, 2n+List.length(&2, Wa.Wasm.Frame, crest)) : Nat}
      +hle = N.le_trans(u.Fuel(fp, 1n+List.length(&2, Wa.Wasm.Frame, crest)), u.Fuel(fp, 2n+List.length(&2, Wa.Wasm.Frame, crest)), Frest,
        N.add_mono(u.mul141(fp), u.mul141(fp), u.mul140(1n+List.length(&2, Wa.Wasm.Frame, crest)), u.mul140(2n+List.length(&2, Wa.Wasm.Frame, crest)),
          N.le_refl(u.mul141(fp)), N.le_add_l(140n, u.mul140(1n+List.length(&2, Wa.Wasm.Frame, crest)))),
        N.le_add_l(140n, u.Fuel(fp, 2n+List.length(&2, Wa.Wasm.Frame, crest))))
      +lk1 = u.lock.le(u.Fuel(fp, 1n+List.length(&2, Wa.Wasm.Frame, crest)), Frest, ts, fs, Con{cfr2, crest}, p1, lim, S.Drop(k0, gs), B1, rs, p2, B2, hle, lk0)
      +esg_lim = {(%el1 : {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, _, S.Drop(k0, gs), B1}} : Wa.Wasm.Step}; esg) :
        {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}} : Wa.Wasm.Step}}
      u.lock.wrap.ret(Frest, k0, ts, fs, fr, cfr, crest, p, lim, gs, B, rs1, p1, B1, rs, p2, B2, esg_lim,
        u.lock.shift(Frest, k0, ts, fs, Con{cfr2, crest}, p1, lim, gs, B1, rs, p2, B2, lk1))

def u.lock.step_sync(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B0: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +fp: Nat, +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat, +k0: Nat,
  s0: Wa.Wasm.Step,
  +es0: {Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step},
  hsync: u.SyncOf(s0, Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, Wa.Wasm.Memory{p, lim, gs, B}), S.Drop(k0, gs)),
  inv: u.FullInv(M.mod.with.ts(funcs), funcs, Con{fr, callers}),
  e0: {Wa.Wasm.call.go(1n+fp, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Con{fr, callers}, Wa.Wasm.Memory{p, lim, [], B}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call},
  ih: @frames1: List<&2, Wa.Wasm.Frame> -> @p1: U32 -> @lim1: U32 -> @gs1: List<&2, Bool> -> @B1: Wa.Wasm.Bytes -> @n1: Nat ->
    u.FullInv(M.mod.with.ts(funcs), funcs, frames1) ->
    {Wa.Wasm.call.go(fp, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames1, Wa.Wasm.Memory{p1, lim1, [], B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim1, [], B2}, n1} : Wa.Wasm.Call} ->
    u.Lock(u.Fuel(fp, List.length(&2, Wa.Wasm.Frame, frames1)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames1, p1, lim1, gs1, B1, rs, p2, B2)) ->
  u.Lock(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Con{fr, callers}, p, lim, gs, B, rs, p2, B2):
  match s0:
    case Wa.Wasm.Step.trap{+m1}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +et = {(%es0 : {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(fp, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.Call.trap{m1} == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      Empty.absurd(u.Lock(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), ts, fs, Con{fr, callers}, p, lim, gs, B, rs, p2, B2),
        u.call.done.inj(Wa.Wasm.Call.trap{m1}, rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0, et))
    case Wa.Wasm.Step.next{+f1, Wa.Wasm.Memory{+p1, +l1, +g1, +B1}}:
      (eg1, esg) = hsync
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +e1_plus = {(%es0 : {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(fp, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, l1, g1, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +e1_nil = {(%eg1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, l1, _, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e1_plus) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, l1, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +el1 = u.step.lim.next(ts, fs, fr, p, lim, [], B, f1, p1, l1, g1, B1, es0)
      +e1_lim = {(%el1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, _, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e1_nil) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +e1 = u.call.plus.done(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, [], B1}), rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0, e1_lim)
      +inv1 = {(%es0 : u.StepPres(ts, funcs, callers, _); u.full.step_inv(prog, regs, funcs, k, M, MD, B0, mok, fr, callers, Wa.Wasm.Memory{p, lim, [], B}, inv)) :
        u.FullInv(ts, funcs, Con{f1, callers})}
      +lk0 = ih(Con{f1, callers}, p1, lim, S.Drop(k0, gs), B1, u.pred(n0), inv1, e1)
      +Frest = {140n+u.Fuel(fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)) : Nat}
      +lk1 = u.lock.le(u.Fuel(fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), Frest, ts, fs, Con{f1, callers}, p1, lim, S.Drop(k0, gs), B1, rs, p2, B2,
        N.le_add_l(140n, u.Fuel(fp, 1n+List.length(&2, Wa.Wasm.Frame, callers))), lk0)
      +esg_lim = {(%el1 : {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.next{f1, Wa.Wasm.Memory{p1, _, S.Drop(k0, gs), B1}} : Wa.Wasm.Step}; esg) :
        {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.next{f1, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}} : Wa.Wasm.Step}}
      u.lock.wrap.next(Frest, k0, ts, fs, fr, callers, p, lim, gs, B, f1, p1, B1, rs, p2, B2, esg_lim,
        u.lock.shift(Frest, k0, ts, fs, Con{f1, callers}, p1, lim, gs, B1, rs, p2, B2, lk1))
    case Wa.Wasm.Step.call{+callee, +caller, Wa.Wasm.Memory{+p1, +l1, +g1, +B1}}:
      (eg1, esg) = hsync
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +e1_plus = {(%es0 : {Wa.Wasm.call.stepped(_, callers, frs => m => Wa.Wasm.call.go(fp, ts, fs, frs, m)) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, l1, g1, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +e1_nil = {(%eg1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, l1, _, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e1_plus) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, l1, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +el1 = u.step.lim.call.eq(ts, fs, fr, p, lim, [], B, callee, caller, p1, l1, g1, B1, es0)
      +e1_lim = {(%el1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, _, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}; e1_nil) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
      +e1 = u.call.plus.done(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, [], B1}), rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0, e1_lim)
      +inv1 = {(%es0 : u.StepPres(ts, funcs, callers, _); u.full.step_inv(prog, regs, funcs, k, M, MD, B0, mok, fr, callers, Wa.Wasm.Memory{p, lim, [], B}, inv)) :
        u.FullInv(ts, funcs, Con{callee, Con{caller, callers}})}
      +lk0 = ih(Con{callee, Con{caller, callers}}, p1, lim, S.Drop(k0, gs), B1, u.pred(n0), inv1, e1)
      +Frest = {140n+u.Fuel(fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)) : Nat}
      +lk1 = {(%u.fuel.call(fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)) :
          u.Lock(_, ts, fs, Con{callee, Con{caller, callers}}, p1, lim, S.Drop(k0, gs), B1, rs, p2, B2); lk0) :
        u.Lock(Frest, ts, fs, Con{callee, Con{caller, callers}}, p1, lim, S.Drop(k0, gs), B1, rs, p2, B2)}
      +esg_lim = {(%el1 : {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p1, _, S.Drop(k0, gs), B1}} : Wa.Wasm.Step}; esg) :
        {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, gs, B}) == Wa.Wasm.Step.call{callee, caller, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}} : Wa.Wasm.Step}}
      u.lock.wrap.call(Frest, k0, ts, fs, fr, callers, p, lim, gs, B, callee, caller, p1, B1, rs, p2, B2, esg_lim,
        u.lock.shift(Frest, k0, ts, fs, Con{callee, Con{caller, callers}}, p1, lim, gs, B1, rs, p2, B2, lk1))
    case Wa.Wasm.Step.done{+rs1, Wa.Wasm.Memory{+p1, +l1, +g1, +B1}}:
      (eg1, esg) = hsync
      u.lock.step_done(prog, regs, funcs, k, M, MD, B0, mok, fp, fr, callers, p, lim, gs, B, rs, p2, B2, n0, k0, rs1, p1, l1, g1, B1, es0, eg1, esg, inv, e0, ih)

def u.lockstep.go(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B0: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +fp: Nat, +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat,
  sy: u.StepSync(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, p, lim, gs, B),
  inv: u.FullInv(M.mod.with.ts(funcs), funcs, Con{fr, callers}),
  e0: {Wa.Wasm.call.go(1n+fp, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Con{fr, callers}, Wa.Wasm.Memory{p, lim, [], B}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call},
  ih: @frames1: List<&2, Wa.Wasm.Frame> -> @p1: U32 -> @lim1: U32 -> @gs1: List<&2, Bool> -> @B1: Wa.Wasm.Bytes -> @n1: Nat ->
    u.FullInv(M.mod.with.ts(funcs), funcs, frames1) ->
    {Wa.Wasm.call.go(fp, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames1, Wa.Wasm.Memory{p1, lim1, [], B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim1, [], B2}, n1} : Wa.Wasm.Call} ->
    u.Lock(u.Fuel(fp, List.length(&2, Wa.Wasm.Frame, frames1)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames1, p1, lim1, gs1, B1, rs, p2, B2)) ->
  u.Lock(u.Fuel(1n+fp, 1n+List.length(&2, Wa.Wasm.Frame, callers)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Con{fr, callers}, p, lim, gs, B, rs, p2, B2):
  match sy:
    case Inr{href}:
      Inr{(0n, u.refuse(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), funcs, fp, fr, callers, p, lim, gs, B, href, inv))}
    case Inl{r}:
      (+k0, hsync) = r
      u.lock.step_sync(prog, regs, funcs, k, M, MD, B0, mok, fp, fr, callers, p, lim, gs, B, rs, p2, B2, n0, k0,
        Wa.Wasm.step(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), fr, Wa.Wasm.Memory{p, lim, [], B}),
        {==}, hsync, inv, e0, ih)

# Main uniform-fuel lockstep theorem!
def u.lockstep(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +k: U32, +M: U32, +MD: U32, +B0: Nat,
  +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  f: Nat, frames: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +gs: List<&2, Bool>, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat,
  inv: u.FullInv(M.mod.with.ts(funcs), funcs, frames),
  e0: {Wa.Wasm.call.go(f, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames, Wa.Wasm.Memory{p, lim, [], B}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}) ->
  u.Lock(u.Fuel(f, List.length(&2, Wa.Wasm.Frame, frames)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames, p, lim, gs, B, rs, p2, B2):
  match f frames:
    case 0n _:
      Empty.absurd(u.Lock(u.Fuel(0n, List.length(&2, Wa.Wasm.Frame, frames)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), frames, p, lim, gs, B, rs, p2, B2),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0, e0))
    case 1n+fp Nil{}:
      Empty.absurd(u.Lock(u.Fuel(1n+fp, 0n), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, k), Nil{}, p, lim, gs, B, rs, p2, B2),
        u.call.done.inj(Wa.Wasm.Call.trap{Wa.Wasm.Memory{p, lim, [], B}}, rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0, e0))
    case 1n+(+fp) Con{+fr, +callers}:
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      u.lockstep.go(prog, regs, funcs, k, M, MD, B0, mok, fp, fr, callers, p, lim, gs, B, rs, p2, B2, n0,
        u.step.sync(ts, fs, fr, p, lim, gs, B), inv, e0,
        frames1 => p1 => lim1 => gs1 => B1 => n1 => inv1 => e1 =>
          u.lockstep(prog, regs, funcs, k, M, MD, B0, mok, fp, frames1, p1, lim1, gs1, B1, rs, p2, B2, n1, inv1, e1))


# Section 7: Host-level uniform fuel theorem (u.host.uniform)
# -----------------------------------------------------------

def u.HO(+x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +y: Wa.Wasm.Outcome) -> Data:
  S.OR({y == x : Wa.Wasm.Outcome}, S.EX(k => S.P2({List.get(&2, Bool, gs, k) == Some{False{}} : Maybe<&2, Bool>},
    {y == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})))

def u.is_ro(x: Wa.Wasm.Outcome) -> Data:
  match x:
    case Wa.Wasm.Outcome.result{_}: Unit
    case Wa.Wasm.Outcome.out_of_memory{}: Unit
    case Wa.Wasm.Outcome.no_result{}: Unit
    case _: Empty

def u.ro.bad(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, hx: u.is_ro(x), hy: u.is_ro(y) -> Empty, e: {y == x : Wa.Wasm.Outcome}) -> Empty:
  hy((%Equal.sym(Wa.Wasm.Outcome, y, x, e) : u.is_ro(_); hx))

def u.sdrop.nil(k: Nat) -> {S.Drop(k, []) == [] : List<&2, Bool>}:
  match k:
    case 0n: {==}
    case 1n+p: u.sdrop.nil(p)

def u.ne.max(+x: U32, +c: U32, h: {U32.is_le(x, c) == True{} : Bool}, hc: {U32.is_le(4294967295, c) == False{} : Bool}) ->
  {U32.is_eq(x, 4294967295) == False{} : Bool}:
  Y.U32.ne(x, 4294967295, ex => N.false_ne_true(Equal.trans(Bool, False{}, U32.is_le(4294967295, c), True{},
    Equal.sym(Bool, U32.is_le(4294967295, c), False{}, hc),
    {(%ex : {U32.is_le(_, c) == True{} : Bool}; h) : {U32.is_le(4294967295, c) == True{} : Bool}})))

def u.le.min.if(c: Bool, +p: U32, +m: U32, h1: {U32.is_le(p, m) == True{} : Bool}, h2: {U32.is_le(p, 65536) == True{} : Bool}) ->
  {U32.is_le(p, Wa.Wasm.min.if(c, m, 65536)) == True{} : Bool}:
  match c:
    case True{}: h1
    case False{}: h2

def u.le.min(+p: U32, +m: U32, h1: {U32.is_le(p, m) == True{} : Bool}, h2: {U32.is_le(p, 65536) == True{} : Bool}) ->
  {U32.is_le(p, Wa.Wasm.min(m, 65536)) == True{} : Bool}:
  u.le.min.if(U32.is_le(m, 65536), p, m, h1, h2)

def u.status.gs_irrel(z: Bool, o: Bool, t: Bool, +p: U32, +lim: U32, +g1: List<&2, Bool>, +g2: List<&2, Bool>, +B: Wa.Wasm.Bytes) ->
  {Wa.Wasm.run.status(z, o, t, Wa.Wasm.Memory{p, lim, g1, B}) == Wa.Wasm.run.status(z, o, t, Wa.Wasm.Memory{p, lim, g2, B}) : Wa.Wasm.Outcome}:
  match z o t:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

# Generalized call dichotomy: if msteps reaches done{rs0, mm}, any fuel call.go is not_done or done{rs0, mm, j}
def u.DICH(c: Wa.Wasm.Call, -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory) -> Data:
  S.OR({c == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}, S.EX(j => {c == Wa.Wasm.Call.done{rs0, mm, j} : Wa.Wasm.Call}))

def u.dich.plus(+c: Wa.Wasm.Call, -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory, q: u.DICH(c, rs0, mm)) -> u.DICH(Wa.Wasm.call.plus(c), rs0, mm):
  match q:
    case Inl{e}: Inl{Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z), c, Wa.Wasm.Call.not_done{}, e)}
    case Inr{r}:
      (+j, ec) = r
      Inr{(1n+j, Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z), c, Wa.Wasm.Call.done{rs0, mm, j}, ec))}

def u.dich.done.of(-rs: List<&2, U32>, -m1: Wa.Wasm.Memory, -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory,
  q: S.P2({rs == rs0 : List<&2, U32>}, {m1 == mm : Wa.Wasm.Memory})) ->
  {Wa.Wasm.Call.done{rs, m1, 1n} == Wa.Wasm.Call.done{rs0, mm, 1n} : Wa.Wasm.Call}:
  (er, em) = q
  %Equal.sym(List<&2, U32>, rs, rs0, er) : {Wa.Wasm.Call.done{_, m1, 1n} == Wa.Wasm.Call.done{rs0, mm, 1n} : Wa.Wasm.Call}
  %Equal.sym(Wa.Wasm.Memory, m1, mm, em) : {Wa.Wasm.Call.done{rs0, _, 1n} == Wa.Wasm.Call.done{rs0, mm, 1n} : Wa.Wasm.Call}
  {==}

def u.dich.done(+N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, -rs: List<&2, U32>, -m1: Wa.Wasm.Memory,
  -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory,
  e: {S.msteps(N0, ts, fns, S.MStep.done{rs, m1}) == S.MStep.done{rs0, mm} : S.MStep}) ->
  {Wa.Wasm.Call.done{rs, m1, 1n} == Wa.Wasm.Call.done{rs0, mm, 1n} : Wa.Wasm.Call}:
  u.dich.done.of(rs, m1, rs0, mm, S.gd.done(rs, m1, rs0, mm, Equal.trans(S.MStep, S.MStep.done{rs, m1}, S.msteps(N0, ts, fns, S.MStep.done{rs, m1}), S.MStep.done{rs0, mm},
    Equal.sym(S.MStep, S.msteps(N0, ts, fns, S.MStep.done{rs, m1}), S.MStep.done{rs, m1}, S.steps.done(N0, ts, fns, rs, m1)), e)))

def u.dich.trap(+N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, -m1: Wa.Wasm.Memory,
  -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory,
  e: {S.msteps(N0, ts, fns, S.MStep.trap{m1}) == S.MStep.done{rs0, mm} : S.MStep}) -> Empty:
  S.trap.not_done(m1, rs0, mm, Equal.trans(S.MStep, S.MStep.trap{m1}, S.msteps(N0, ts, fns, S.MStep.trap{m1}), S.MStep.done{rs0, mm},
    Equal.sym(S.MStep, S.msteps(N0, ts, fns, S.MStep.trap{m1}), S.MStep.trap{m1}, S.steps.trap(N0, ts, fns, m1)), e))

def u.dich.ret(+F1: Nat, +N1: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>,
  +m1: Wa.Wasm.Memory, -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory, e: {S.msteps(N1, ts, fns, S.mstep.ret(rs, callers, m1)) == S.MStep.done{rs0, mm} : S.MStep},
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> {S.msteps(N1, ts, fns, S.MStep.next{fs2, m2}) == S.MStep.done{rs0, mm} : S.MStep} ->
    u.DICH(Wa.Wasm.call.go(F1, ts, fns, fs2, m2), rs0, mm)) ->
  u.DICH(Wa.Wasm.call.return(rs, callers, m1, fs2 => m2 => Wa.Wasm.call.go(F1, ts, fns, fs2, m2)), rs0, mm):
  match callers:
    case Nil{}: Inr{(1n, u.dich.done(N1, ts, fns, rs, m1, rs0, mm, e))}
    case Con{Wa.Wasm.Frame{+code, +ls, +res, +stk, +loc}, +rest}:
      u.dich.plus(Wa.Wasm.call.go(F1, ts, fns, Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m1), rs0, mm,
        ih(Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m1, e))

def u.dich.stepped(+F1: Nat, +N1: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, s: Wa.Wasm.Step, +callers: List<&2, Wa.Wasm.Frame>,
  -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory, e: {S.msteps(N1, ts, fns, S.mstep.of(s, callers)) == S.MStep.done{rs0, mm} : S.MStep},
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> {S.msteps(N1, ts, fns, S.MStep.next{fs2, m2}) == S.MStep.done{rs0, mm} : S.MStep} ->
    u.DICH(Wa.Wasm.call.go(F1, ts, fns, fs2, m2), rs0, mm)) ->
  u.DICH(Wa.Wasm.call.stepped(s, callers, fs2 => m2 => Wa.Wasm.call.go(F1, ts, fns, fs2, m2)), rs0, mm):
  match s:
    case Wa.Wasm.Step.next{+g, +m1}: u.dich.plus(Wa.Wasm.call.go(F1, ts, fns, Con{g, callers}, m1), rs0, mm, ih(Con{g, callers}, m1, e))
    case Wa.Wasm.Step.call{+callee, +caller, +m1}: u.dich.plus(Wa.Wasm.call.go(F1, ts, fns, Con{callee, Con{caller, callers}}, m1), rs0, mm, ih(Con{callee, Con{caller, callers}}, m1, e))
    case Wa.Wasm.Step.done{+rs, +m1}: u.dich.ret(F1, N1, ts, fns, rs, callers, m1, rs0, mm, e, ih)
    case Wa.Wasm.Step.trap{+m1}: Empty.absurd(u.DICH(Wa.Wasm.Call.trap{m1}, rs0, mm), u.dich.trap(N1, ts, fns, m1, rs0, mm, e))

def u.call.dich(+F: Nat, +N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fs: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  -rs0: List<&2, U32>, -mm: Wa.Wasm.Memory, e: {S.msteps(N0, ts, fns, S.MStep.next{fs, m}) == S.MStep.done{rs0, mm} : S.MStep}) ->
  u.DICH(Wa.Wasm.call.go(F, ts, fns, fs, m), rs0, mm):
  match F:
    case 0n: Inl{{==}}
    case 1n+(+F1):
      match N0:
        case 0n: Empty.absurd(u.DICH(Wa.Wasm.call.go(1n+F1, ts, fns, fs, m), rs0, mm), S.next.not_done(fs, m, rs0, mm, e))
        case 1n+(+N1):
          match fs:
            case Nil{}: Empty.absurd(u.DICH(Wa.Wasm.Call.trap{m}, rs0, mm), S.trap.not_done(m, rs0, mm, e))
            case Con{+f, +callers}:
              u.dich.stepped(F1, N1, ts, fns, Wa.Wasm.step(ts, fns, f, m), callers, rs0, mm, e,
                fs2 => m2 => e2 => u.call.dich(F1, N1, ts, fns, fs2, m2, rs0, mm, e2))

# Every call.go run from gs = [] preserves lim and gs = []
def u.call.go.lim_nil.done(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fp: Nat,
  +fr: Wa.Wasm.Frame, callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +l2: U32, +g2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +n0: Nat,
  +rs1: List<&2, U32>, +p1: U32, +l1: U32, +g1: List<&2, Bool>, +B1: Wa.Wasm.Bytes,
  +es0: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}) == Wa.Wasm.Step.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}} : Wa.Wasm.Step},
  eg1: {g1 == [] : List<&2, Bool>},
  e0: {Wa.Wasm.call.return(rs1, callers, Wa.Wasm.Memory{p1, l1, g1, B1}, frs => m => Wa.Wasm.call.go(fp, ts, fs, frs, m)) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call},
  ih: @frames1: List<&2, Wa.Wasm.Frame> -> @p1: U32 -> @lim1: U32 -> @B1: Wa.Wasm.Bytes -> @n1: Nat ->
    {Wa.Wasm.call.go(fp, ts, fs, frames1, Wa.Wasm.Memory{p1, lim1, [], B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n1} : Wa.Wasm.Call} ->
    S.P2({l2 == lim1 : U32}, {g2 == [] : List<&2, Bool>})) ->
  S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}):
  match callers:
    case Nil{}:
      +el1 = u.step.lim.done(ts, fs, fr, p, lim, [], B, rs1, p1, l1, g1, B1, es0)
      +em = Equal.cong(Wa.Wasm.Call, Wa.Wasm.Memory, z => u.done.mem(z), Wa.Wasm.Call.done{rs1, Wa.Wasm.Memory{p1, l1, g1, B1}, 1n}, Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0}, e0)
      (Equal.trans(U32, l2, l1, lim, Equal.sym(U32, l1, l2, Equal.cong(Wa.Wasm.Memory, U32, z => u.mem.lim(z), Wa.Wasm.Memory{p1, l1, g1, B1}, Wa.Wasm.Memory{p2, l2, g2, B2}, em)), el1),
       Equal.trans(List<&2, Bool>, g2, g1, [], Equal.sym(List<&2, Bool>, g1, g2, Equal.cong(Wa.Wasm.Memory, List<&2, Bool>, z => u.mem.gs(z), Wa.Wasm.Memory{p1, l1, g1, B1}, Wa.Wasm.Memory{p2, l2, g2, B2}, em)), eg1))
    case Con{Wa.Wasm.Frame{+cc, +cl, +cr, +cs, +clo}, +crest}:
      +el1 = u.step.lim.done(ts, fs, fr, p, lim, [], B, rs1, p1, l1, g1, B1, es0)
      +cfr2 = {Wa.Wasm.Frame{cc, cl, cr, List.append(&2, U32, List.reverse(&2, U32, rs1), cs), clo} : Wa.Wasm.Frame}
      +e1_nil = {(%eg1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, l1, _, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, l1, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}}
      +e1_lim = {(%el1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, _, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}; e1_nil) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, lim, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}}
      ih(Con{cfr2, crest}, p1, lim, B1, u.pred(n0), u.call.plus.done(Wa.Wasm.call.go(fp, ts, fs, Con{cfr2, crest}, Wa.Wasm.Memory{p1, lim, [], B1}), rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0, e1_lim))

def u.call.go.lim_nil.step(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fp: Nat,
  +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +l2: U32, +g2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +n0: Nat,
  s0: Wa.Wasm.Step,
  +es0: {Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}) == s0 : Wa.Wasm.Step},
  hsync: u.SyncOf(s0, Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), []),
  e0: {Wa.Wasm.call.stepped(s0, callers, frs => m => Wa.Wasm.call.go(fp, ts, fs, frs, m)) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call},
  ih: @frames1: List<&2, Wa.Wasm.Frame> -> @p1: U32 -> @lim1: U32 -> @B1: Wa.Wasm.Bytes -> @n1: Nat ->
    {Wa.Wasm.call.go(fp, ts, fs, frames1, Wa.Wasm.Memory{p1, lim1, [], B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n1} : Wa.Wasm.Call} ->
    S.P2({l2 == lim1 : U32}, {g2 == [] : List<&2, Bool>})) ->
  S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}):
  match s0:
    case Wa.Wasm.Step.trap{m1}:
      Empty.absurd(S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}),
        u.call.done.inj(Wa.Wasm.Call.trap{m1}, rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0, e0))
    case Wa.Wasm.Step.next{+f1, Wa.Wasm.Memory{+p1, +l1, +g1, +B1}}:
      (eg1, _) = hsync
      +el1 = u.step.lim.next(ts, fs, fr, p, lim, [], B, f1, p1, l1, g1, B1, es0)
      +e1_nil = {(%eg1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, l1, _, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, l1, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}}
      +e1_lim = {(%el1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, _, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}; e1_nil) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}}
      ih(Con{f1, callers}, p1, lim, B1, u.pred(n0), u.call.plus.done(Wa.Wasm.call.go(fp, ts, fs, Con{f1, callers}, Wa.Wasm.Memory{p1, lim, [], B1}), rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0, e1_lim))
    case Wa.Wasm.Step.call{+callee, +caller, Wa.Wasm.Memory{+p1, +l1, +g1, +B1}}:
      (eg1, _) = hsync
      +el1 = u.step.lim.call.eq(ts, fs, fr, p, lim, [], B, callee, caller, p1, l1, g1, B1, es0)
      +e1_nil = {(%eg1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, l1, _, B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}; e0) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, l1, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}}
      +e1_lim = {(%el1 : {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, _, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}; e1_nil) :
        {Wa.Wasm.call.plus(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, [], B1})) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}}
      ih(Con{callee, Con{caller, callers}}, p1, lim, B1, u.pred(n0), u.call.plus.done(Wa.Wasm.call.go(fp, ts, fs, Con{callee, Con{caller, callers}}, Wa.Wasm.Memory{p1, lim, [], B1}), rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0, e1_lim))
    case Wa.Wasm.Step.done{+rs1, Wa.Wasm.Memory{+p1, +l1, +g1, +B1}}:
      (eg1, _) = hsync
      u.call.go.lim_nil.done(ts, fs, fp, fr, callers, p, lim, B, rs, p2, l2, g2, B2, n0, rs1, p1, l1, g1, B1, es0, eg1, e0, ih)

def u.call.go.lim_nil.sy(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fp: Nat,
  +fr: Wa.Wasm.Frame, +callers: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +l2: U32, +g2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +n0: Nat,
  sy: u.StepSync(ts, fs, fr, p, lim, [], B),
  e0: {Wa.Wasm.call.go(1n+fp, ts, fs, Con{fr, callers}, Wa.Wasm.Memory{p, lim, [], B}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call},
  ih: @frames1: List<&2, Wa.Wasm.Frame> -> @p1: U32 -> @lim1: U32 -> @B1: Wa.Wasm.Bytes -> @n1: Nat ->
    {Wa.Wasm.call.go(fp, ts, fs, frames1, Wa.Wasm.Memory{p1, lim1, [], B1}) ==
      Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n1} : Wa.Wasm.Call} ->
    S.P2({l2 == lim1 : U32}, {g2 == [] : List<&2, Bool>})) ->
  S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}):
  match sy:
    case Inr{href}:
      (_, r1) = href
      (_, r2) = r1
      (_, r3) = r2
      (_, r4) = r3
      (_, r5) = r4
      (_, r6) = r5
      (_, r7) = r6
      (hgr, _) = r7
      Empty.absurd(S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}), N.true_ne_false(hgr))
    case Inl{r}:
      (+k0, hsync) = r
      u.call.go.lim_nil.step(ts, fs, fp, fr, callers, p, lim, B, rs, p2, l2, g2, B2, n0,
        Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), {==},
        {(%u.sdrop.nil(k0) : u.SyncOf(Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), _); hsync) :
          u.SyncOf(Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), Wa.Wasm.step(ts, fs, fr, Wa.Wasm.Memory{p, lim, [], B}), [])},
        e0, ih)

def u.call.go.lim_nil(+ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  f: Nat, frames: List<&2, Wa.Wasm.Frame>, +p: U32, +lim: U32, +B: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +l2: U32, +g2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +n0: Nat,
  e0: {Wa.Wasm.call.go(f, ts, fs, frames, Wa.Wasm.Memory{p, lim, [], B}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call}) ->
  S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}):
  match f frames:
    case 0n _:
      Empty.absurd(S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}),
        u.call.done.inj(Wa.Wasm.Call.not_done{}, rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0, e0))
    case 1n+fp Nil{}:
      Empty.absurd(S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>}),
        u.call.done.inj(Wa.Wasm.Call.trap{Wa.Wasm.Memory{p, lim, [], B}}, rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0, e0))
    case 1n+(+fp) Con{+fr, +callers}:
      u.call.go.lim_nil.sy(ts, fs, fp, fr, callers, p, lim, B, rs, p2, l2, g2, B2, n0,
        u.step.sync(ts, fs, fr, p, lim, [], B), e0,
        frames1 => p1 => lim1 => B1 => n1 => e1 => u.call.go.lim_nil(ts, fs, fp, frames1, p1, lim1, B1, rs, p2, l2, g2, B2, n1, e1))

# Step 5: run() uniform-fuel lockstep
def u.host.run_body.done(+X: Wa.Wasm.Module, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +B1: Wa.Wasm.Bytes,
  rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat, +x: Wa.Wasm.Outcome, +F1: Nat, +kd: Nat, +n1: Nat,
  hx: u.is_ro(x),
  ex: {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0}, X)) == x : Wa.Wasm.Outcome},
  ec: {Wa.Wasm.call.go(F1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, S.Drop(kd, S.Drop(k0, gs)), B2}, n1} : Wa.Wasm.Call}) ->
  u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), X))):
  match rs:
    case Nil{}:
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), X))),
        u.ro.bad(x, Wa.Wasm.Outcome.trap{}, hx, z => z, ex))
    case Con{+s, +rs_t}:
      Inl{(%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call.go(F1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}),
          Wa.Wasm.Call.done{Con{s, rs_t}, Wa.Wasm.Memory{p2, lim, S.Drop(kd, S.Drop(k0, gs)), B2}, n1}, ec) :
        {Wa.Wasm.run.ran(Wa.Wasm.invoked(_, X)) == x : Wa.Wasm.Outcome};
        Equal.trans(Wa.Wasm.Outcome,
          Wa.Wasm.run.status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wa.Wasm.Memory{p2, lim, S.Drop(kd, S.Drop(k0, gs)), B2}),
          Wa.Wasm.run.status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wa.Wasm.Memory{p2, lim, [], B2}), x,
          u.status.gs_irrel(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), p2, lim, S.Drop(kd, S.Drop(k0, gs)), [], B2), ex))}

def u.host.run_body.lock(+X: Wa.Wasm.Module, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>,
  +fr: Wa.Wasm.Frame, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +B1: Wa.Wasm.Bytes,
  +rs: List<&2, U32>, +p2: U32, +B2: Wa.Wasm.Bytes, +n0: Nat, +x: Wa.Wasm.Outcome, +F1: Nat,
  hx: u.is_ro(x),
  ex: {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0}, X)) == x : Wa.Wasm.Outcome},
  lk: u.Lock(F1, ts, fs, [fr], p1, lim, S.Drop(k0, gs), B1, rs, p2, B2)) ->
  u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), X))):
  match lk:
    case Inr{r}:
      (+kr, r1) = r
      (hg, r2) = r1
      (+mm, r3) = r2
      (+nr, ec) = r3
      Inr{(Nat.add(k0, kr), (Equal.trans(Maybe<&2, Bool>, List.get(&2, Bool, gs, Nat.add(k0, kr)), List.get(&2, Bool, S.Drop(k0, gs), kr), Some{False{}}, S.get.add(k0, gs, kr), hg),
        (%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call.go(F1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), Wa.Wasm.Call.done{[1], mm, nr}, ec) :
          {Wa.Wasm.run.ran(Wa.Wasm.invoked(_, X)) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; {==})))}
    case Inl{r}:
      (+kd, r1) = r
      (+n1, ec) = r1
      u.host.run_body.done(X, ts, fs, fr, p1, lim, gs, k0, B1, rs, p2, B2, n0, x, F1, kd, n1, hx, ex, ec)

def u.host.run_body.done_go2(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +a: U32, +len: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +B1: Wa.Wasm.Bytes,
  +f1: Nat, +F1: Nat, hF1: N.Le(u.Fuel(f1, 1n), F1), +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  +rs: List<&2, U32>, +p2: U32, +l2: U32, +g2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +n0: Nat,
  ec0: {Wa.Wasm.call.go(f1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
      List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, [], B1}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call},
  e0: {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0}, Cr.Cir.module.with(prog, regs, funcs, cells))) == x : Wa.Wasm.Outcome},
  +el2: {l2 == lim : U32}, +eg2: {g2 == [] : List<&2, Bool>}) ->
  u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
      List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), Cr.Cir.module.with(prog, regs, funcs, cells)))):
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +fr = {Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, k)), Nil{}, 1n, Nil{}, List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))} : Wa.Wasm.Frame}
  +ec1 = {(%eg2 : {Wa.Wasm.call.go(f1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, _, B2}, n0} : Wa.Wasm.Call}; ec0) :
    {Wa.Wasm.call.go(f1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, [], B2}, n0} : Wa.Wasm.Call}}
  +ec_clean = {(%el2 : {Wa.Wasm.call.go(f1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, _, [], B2}, n0} : Wa.Wasm.Call}; ec1) :
    {Wa.Wasm.call.go(f1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, [], B1}) == Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0} : Wa.Wasm.Call}}
  +inv0 : u.FullInv(ts, funcs, [fr]) =
    Inr{(0n, Inl{(regs, ({==}, ({==}, ({==}, (Equal.cong(Nat, Nat, z => 2n+z, List.length(&2, U32, List.replicate(U32, 6n+regs, 0)), 6n+regs, u.len.rep(U32, 6n+regs, 0)),
      u.run_pre.ok(prog, regs, funcs, k, M, MD, B0, mok))))))})}
  +lk0 = u.lockstep(prog, regs, funcs, k, M, MD, B0, mok, f1, [fr], p1, lim, S.Drop(k0, gs), B1, rs, p2, B2, n0, inv0, ec_clean)
  +lk1 = u.lock.le(u.Fuel(f1, 1n), F1, ts, fs, [fr], p1, lim, S.Drop(k0, gs), B1, rs, p2, B2, hF1, lk0)
  +ex1 = {(%eg2 : {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, _, B2}, n0}, X)) == x : Wa.Wasm.Outcome}; e0) :
    {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, [], B2}, n0}, X)) == x : Wa.Wasm.Outcome}}
  +ex = {(%el2 : {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, _, [], B2}, n0}, X)) == x : Wa.Wasm.Outcome}; ex1) :
    {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, lim, [], B2}, n0}, X)) == x : Wa.Wasm.Outcome}}
  u.host.run_body.lock(X, ts, fs, fr, p1, lim, gs, k0, B1, rs, p2, B2, n0, x, F1, hx, ex, lk1)

def u.host.run_body.done_go(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +a: U32, +len: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +B1: Wa.Wasm.Bytes,
  +f1: Nat, +F1: Nat, hF1: N.Le(u.Fuel(f1, 1n), F1), +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  +rs: List<&2, U32>, +p2: U32, +l2: U32, +g2: List<&2, Bool>, +B2: Wa.Wasm.Bytes, +n0: Nat,
  ec0: {Wa.Wasm.call.go(f1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
      List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, [], B1}) ==
    Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0} : Wa.Wasm.Call},
  e0: {Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.Call.done{rs, Wa.Wasm.Memory{p2, l2, g2, B2}, n0}, Cr.Cir.module.with(prog, regs, funcs, cells))) == x : Wa.Wasm.Outcome},
  hln: S.P2({l2 == lim : U32}, {g2 == [] : List<&2, Bool>})) ->
  u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
      List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), Cr.Cir.module.with(prog, regs, funcs, cells)))):
  (el2, eg2) = hln
  u.host.run_body.done_go2(prog, regs, funcs, cells, M, MD, B0, mok, a, len, p1, lim, gs, k0, B1, f1, F1, hF1, x, hx, rs, p2, l2, g2, B2, n0, ec0, e0, el2, eg2)

def u.host.run_body.case(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +a: U32, +len: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +B1: Wa.Wasm.Bytes,
  +f1: Nat, +F1: Nat, hF1: N.Le(u.Fuel(f1, 1n), F1), +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  c0: Wa.Wasm.Call,
  +ec0: {Wa.Wasm.call.go(f1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
      List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, [], B1}) == c0 : Wa.Wasm.Call},
  e0: {Wa.Wasm.run.ran(Wa.Wasm.invoked(c0, Cr.Cir.module.with(prog, regs, funcs, cells))) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
      List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), Cr.Cir.module.with(prog, regs, funcs, cells)))):
  match c0:
    case Wa.Wasm.Call.not_done{}:
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
        [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
          List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), Cr.Cir.module.with(prog, regs, funcs, cells)))),
        u.ro.bad(x, Wa.Wasm.Outcome.not_done{}, hx, z => z, e0))
    case Wa.Wasm.Call.trap{_}:
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.ran(Wa.Wasm.invoked(Wa.Wasm.call.go(F1, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
        [Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Nil{}, 1n, Nil{},
          List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))}], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), B1}), Cr.Cir.module.with(prog, regs, funcs, cells)))),
        u.ro.bad(x, Wa.Wasm.Outcome.trap{}, hx, z => z, e0))
    case Wa.Wasm.Call.done{+rs, Wa.Wasm.Memory{+p2, +l2, +g2, +B2}, +n0}:
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +fr = {Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, k)), Nil{}, 1n, Nil{}, List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))} : Wa.Wasm.Frame}
      u.host.run_body.done_go(prog, regs, funcs, cells, M, MD, B0, mok, a, len, p1, lim, gs, k0, B1, f1, F1, hF1, x, hx, rs, p2, l2, g2, B2, n0, ec0, e0,
        u.call.go.lim_nil(ts, fs, f1, [fr], p1, lim, B1, rs, p2, l2, g2, B2, n0, ec0))

# Step 4: after alloc succeeds with address a and pages p1
def u.host.after_alloc.fits(bf: Bool, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +a: U32, +len: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +BM0: Wa.Wasm.Bytes,
  +f1: Nat, +F1: Nat, hF1: N.Le(u.Fuel(f1, 1n), F1), +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.written(bf, f1, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p1, lim, [], Wa.Wasm.write.bytes(i, a, BM0)}}, a, len) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.written(bf, F1, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), Wa.Wasm.write.bytes(i, a, BM0)}}, a, len)):
  match bf:
    case False{}: Inl{e0}
    case True{}:
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +B1 = Wa.Wasm.write.bytes(i, a, BM0)
      +fr = {Wa.Wasm.Frame{M.body(Cr.Cir.run(prog, regs, k)), Nil{}, 1n, Nil{}, List.append(&2, U32, [a, len], List.replicate(U32, 6n+regs, 0))} : Wa.Wasm.Frame}
      u.host.run_body.case(prog, regs, funcs, cells, M, MD, B0, mok, a, len, p1, lim, gs, k0, B1, f1, F1, hF1, x, hx,
        Wa.Wasm.call.go(f1, ts, fs, [fr], Wa.Wasm.Memory{p1, lim, [], B1}), {==}, e0)

def u.host.after_alloc.eq(beq: Bool, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +a: U32, +len: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +BM0: Wa.Wasm.Bytes,
  +f1: Nat, +F1: Nat, hF1: N.Le(u.Fuel(f1, 1n), F1), +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.alloced.if(beq, f1, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p1, lim, [], BM0}}, a, len, i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.alloced.if(beq, F1, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), BM0}}, a, len, i)):
  match beq:
    case True{}: Inl{e0}
    case False{}:
      u.host.after_alloc.fits(Wa.Wasm.fits(p1, a, len), prog, regs, funcs, cells, M, MD, B0, mok, i, a, len, p1, lim, gs, k0, BM0, f1, F1, hF1, x, hx, e0)

# Step 3: alloc(len) synchronization
def u.host.alloc.refused.go(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, +k0: Nat, hg: {List.get(&2, Bool, gs, k0) == Some{False{}} : Maybe<&2, Bool>},
  c: S.EX(j => S.P2({Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}) ==
    Wa.Wasm.Call.done{[4294967295], Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), BM0}, j} : Wa.Wasm.Call}, N.Le(j, 41n)))) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  (+j, c1) = c
  (ec, _) = c1
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
  Inr{(k0, (hg,
    (%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(F, ts, fs, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}),
        Wa.Wasm.Call.done{[4294967295], Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), BM0}, j}, ec) :
      {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), F, len, i) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; {==})))}

def u.host.alloc.refused(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome,
  href: AF.AFR(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, gs, BM0)) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  (+N2, r1) = href
  (+k0, r2) = r1
  (hg, h3) = r2
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
  u.host.alloc.refused.go(prog, regs, funcs, cells, i, len, p0, lim, gs, BM0, f0, x, k0, hg,
    AF.af.done(ts, fs, k, len, Wa.Wasm.Memory{p0, lim, gs, BM0}, 4294967295, Wa.Wasm.Memory{p0, lim, S.Drop(1n, gs), BM0}, F, N.le_add_r(41n, u.Fuel(f0, 1n)), N2, h3))

def u.host.alloc.none.go(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, ex_oom: {Wa.Wasm.Outcome.out_of_memory{} == x : Wa.Wasm.Outcome},
  cg: S.EX(j => S.P2({Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}) ==
    Wa.Wasm.Call.done{[4294967295], Wa.Wasm.Memory{p0, lim, gs, BM0}, j} : Wa.Wasm.Call}, N.Le(j, 41n)))) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  (+jg, cg1) = cg
  (ecg, _) = cg1
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
  Inl{(%Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(F, ts, fs, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}),
      Wa.Wasm.Call.done{[4294967295], Wa.Wasm.Memory{p0, lim, gs, BM0}, jg}, ecg) :
    {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), F, len, i) == x : Wa.Wasm.Outcome}; ex_oom)}

def u.host.alloc.none.dc(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x), +Ng: Nat,
  pg1: S.P2({S.msteps(Ng, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    S.MStep.next{[AF.af.fr0(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len)], Wa.Wasm.Memory{p0, lim, gs, BM0}}) ==
    S.MStep.done{[4294967295], Wa.Wasm.Memory{p0, lim, gs, BM0}} : S.MStep}, N.Le(Ng, 41n)),
  e0: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), f0, len, i) == x : Wa.Wasm.Outcome},
  dc: u.DICH(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), [4294967295], Wa.Wasm.Memory{p0, lim, [], BM0})) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  match dc:
    case Inl{end0}:
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +X = Cr.Cir.module.with(prog, regs, funcs, cells)
      +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, ts, fs, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), X), F, len, i)),
        u.ro.bad(x, Wa.Wasm.Outcome.not_done{}, hx, z => z,
          (%end0 : {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), f0, len, i) == x : Wa.Wasm.Outcome}; e0)))
    case Inr{r}:
      (+j0, ec0) = r
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +X = Cr.Cir.module.with(prog, regs, funcs, cells)
      +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
      +ex_oom = {(%ec0 : {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), f0, len, i) == x : Wa.Wasm.Outcome}; e0) :
        {Wa.Wasm.Outcome.out_of_memory{} == x : Wa.Wasm.Outcome}}
      u.host.alloc.none.go(prog, regs, funcs, cells, i, len, p0, lim, gs, BM0, f0, x, ex_oom,
        AF.af.done(ts, fs, k, len, Wa.Wasm.Memory{p0, lim, gs, BM0}, 4294967295, Wa.Wasm.Memory{p0, lim, gs, BM0}, F, N.le_add_r(41n, u.Fuel(f0, 1n)), Ng, pg1))

def u.host.alloc.none(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  h0: AF.AFS(None{}, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, [], BM0),
  hg: AF.AFS(None{}, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, gs, BM0),
  e0: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), f0, len, i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  match h0:
    case Inr{hr0}:
      (_, r1) = hr0
      (_, r2) = r1
      (hno, _) = r2
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
        1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)),
        S.none.someb(False{}, hno))
    case Inl{h01}:
      (+N0, p01) = h01
      (eq0, _) = p01
      match hg:
        case Inr{href}:
          u.host.alloc.refused(prog, regs, funcs, cells, i, len, p0, lim, gs, BM0, f0, x, href)
        case Inl{hg1}:
          (+Ng, pg1) = hg1
          +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
          +ts = M.mod.with.ts(funcs)
          +fs = M.mod.with.fs(prog, regs, funcs, k)
          u.host.alloc.none.dc(prog, regs, funcs, cells, i, len, p0, lim, gs, BM0, f0, x, hx, Ng, pg1, e0,
            u.call.dich(f0, N0, ts, fs, [AF.af.fr0(k, len)], Wa.Wasm.Memory{p0, lim, [], BM0}, [4294967295], Wa.Wasm.Memory{p0, lim, [], BM0}, eq0))

def u.host.alloc.some.go(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +k0: Nat, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +j0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0_after: {Wa.Wasm.run.alloced.if(U32.is_eq(AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), 4294967295), Nat.sub(f0, j0),
    Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p1, lim, [], BM0}}, AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len, i) == x : Wa.Wasm.Outcome},
  cg: S.EX(j => S.P2({Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}) ==
    Wa.Wasm.Call.done{[AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), BM0}, j} : Wa.Wasm.Call}, N.Le(j, 41n)))) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  (+jg, cg1) = cg
  (ecg, hjg) = cg1
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +a = AF.af.a(k)
  +ts = M.mod.with.ts(funcs)
  +fs = M.mod.with.fs(prog, regs, funcs, k)
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
  +hF1 = N.le_trans(u.Fuel(Nat.sub(f0, j0), 1n), u.Fuel(f0, 1n), Nat.sub(F, jg),
    u.fuel.mono(Nat.sub(f0, j0), f0, 1n, u.sub.le(f0, j0)), u.sub.ge(41n, u.Fuel(f0, 1n), jg, hjg))
  %Equal.sym(Wa.Wasm.Call, Wa.Wasm.call(F, ts, fs, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}),
      Wa.Wasm.Call.done{[a], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), BM0}, jg}, ecg) :
    u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), F, len, i))
  u.host.after_alloc.eq(U32.is_eq(a, 4294967295), prog, regs, funcs, cells, M, MD, B0, mok, i, a, len, p1, lim, gs, k0, BM0,
    Nat.sub(f0, j0), Nat.sub(F, jg), hF1, x, hx, e0_after)

def u.host.alloc.some.dc(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x), +Ng: Nat, +k0: Nat,
  pg3: S.P2({S.msteps(Ng, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    S.MStep.next{[AF.af.fr0(Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len)], Wa.Wasm.Memory{p0, lim, gs, BM0}}) ==
    S.MStep.done{[AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))], Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), BM0}} : S.MStep}, N.Le(Ng, 41n)),
  e0: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), f0, len, i) == x : Wa.Wasm.Outcome},
  dc: u.DICH(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), [AF.af.a(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))], Wa.Wasm.Memory{p1, lim, [], BM0})) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  match dc:
    case Inl{end0}:
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +X = Cr.Cir.module.with(prog, regs, funcs, cells)
      +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(F, ts, fs, 1n, Cr.Cir.alloc(k), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), X), F, len, i)),
        u.ro.bad(x, Wa.Wasm.Outcome.not_done{}, hx, z => z,
          (%end0 : {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), f0, len, i) == x : Wa.Wasm.Outcome}; e0)))
    case Inr{r}:
      (+j0, ec0) = r
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +a = AF.af.a(k)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      +X = Cr.Cir.module.with(prog, regs, funcs, cells)
      +F = {Nat.add(41n, u.Fuel(f0, 1n)) : Nat}
      +e0_after = {(%ec0 : {Wa.Wasm.run.alloced(Wa.Wasm.invoked(_, X), f0, len, i) == x : Wa.Wasm.Outcome}; e0) :
        {Wa.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f0, j0), Wa.Wasm.Instance{X, Wa.Wasm.Memory{p1, lim, [], BM0}}, a, len, i) == x : Wa.Wasm.Outcome}}
      u.host.alloc.some.go(prog, regs, funcs, cells, M, MD, B0, mok, i, len, p0, p1, lim, gs, k0, BM0, f0, j0, x, hx, e0_after,
        AF.af.done(ts, fs, k, len, Wa.Wasm.Memory{p0, lim, gs, BM0}, a, Wa.Wasm.Memory{p1, lim, S.Drop(k0, gs), BM0}, F, N.le_add_r(41n, u.Fuel(f0, 1n)), Ng, pg3))

def u.host.alloc.some(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +p1: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  h0: AF.AFS(Some{p1}, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, [], BM0),
  hg: AF.AFS(Some{p1}, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, gs, BM0),
  e0: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), f0, len, i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  match h0:
    case Inr{hr0}:
      (_, r1) = hr0
      (_, r2) = r1
      (hno, _) = r2
      Empty.absurd(u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
        1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)),
        S.none.someb(False{}, hno))
    case Inl{h01}:
      (+N0, p01) = h01
      (+k0n, p02) = p01
      (p03, _) = p02
      (eq0_raw, _) = p03
      match hg:
        case Inr{href}:
          u.host.alloc.refused(prog, regs, funcs, cells, i, len, p0, lim, gs, BM0, f0, x, href)
        case Inl{hg1}:
          (+Ng, pg1) = hg1
          (+k0, pg2) = pg1
          (pg3, _) = pg2
          +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
          +a = AF.af.a(k)
          +ts = M.mod.with.ts(funcs)
          +fs = M.mod.with.fs(prog, regs, funcs, k)
          +eq0 = {(%u.sdrop.nil(k0n) : {S.msteps(N0, ts, fs, S.MStep.next{[AF.af.fr0(k, len)], Wa.Wasm.Memory{p0, lim, [], BM0}}) == S.MStep.done{[a], Wa.Wasm.Memory{p1, lim, _, BM0}} : S.MStep}; eq0_raw) :
            {S.msteps(N0, ts, fs, S.MStep.next{[AF.af.fr0(k, len)], Wa.Wasm.Memory{p0, lim, [], BM0}}) == S.MStep.done{[a], Wa.Wasm.Memory{p1, lim, [], BM0}} : S.MStep}}
          u.host.alloc.some.dc(prog, regs, funcs, cells, M, MD, B0, mok, i, len, p0, p1, lim, gs, BM0, f0, x, hx, Ng, k0, pg3, e0,
            u.call.dich(f0, N0, ts, fs, [AF.af.fr0(k, len)], Wa.Wasm.Memory{p0, lim, [], BM0}, [a], Wa.Wasm.Memory{p1, lim, [], BM0}, eq0))

def u.host.alloc(r: Maybe<&2, U32>, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +len: U32, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  h0: AF.AFS(r, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, [], BM0),
  hg: AF.AFS(r, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), Cr.Wasm.encode.len(Cr.Cir.Cell, cells), len, p0, lim, gs, BM0),
  e0: {Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(f0, M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, [], BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), f0, len, i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.alloced(Wa.Wasm.invoked(Wa.Wasm.call(Nat.add(41n, u.Fuel(f0, 1n)), M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)),
    1n, Cr.Cir.alloc(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), [len], Wa.Wasm.Memory{p0, lim, gs, BM0}), Cr.Cir.module.with(prog, regs, funcs, cells)), Nat.add(41n, u.Fuel(f0, 1n)), len, i)):
  match r:
    case None{}: u.host.alloc.none(prog, regs, funcs, cells, i, len, p0, lim, gs, BM0, f0, x, hx, h0, hg, e0)
    case Some{+p1}: u.host.alloc.some(prog, regs, funcs, cells, M, MD, B0, mok, i, len, p0, p1, lim, gs, BM0, f0, x, hx, h0, hg, e0)

# Step 2: length32(i)
def u.host.sized(ln: Maybe<&2, U32>, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +p0: U32, +lim: U32, +gs: List<&2, Bool>, +BM0: Wa.Wasm.Bytes,
  +hp0: {U32.is_eq(p0, 4294967295) == False{} : Bool}, +hpl0: {U32.is_le(p0, lim) == True{} : Bool},
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.sized(ln, f0, Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p0, lim, [], BM0}}, i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.sized(ln, Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.Instance{Cr.Cir.module.with(prog, regs, funcs, cells), Wa.Wasm.Memory{p0, lim, gs, BM0}}, i)):
  match ln:
    case None{}: Inl{e0}
    case Some{+len}:
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +ts = M.mod.with.ts(funcs)
      +fs = M.mod.with.fs(prog, regs, funcs, k)
      u.host.alloc(Cr.Cir.alloc.pages(k, len, p0, lim), prog, regs, funcs, cells, M, MD, B0, mok, i, len, p0, lim, gs, BM0, f0, x, hx,
        AF.af.steps(ts, fs, k, len, p0, lim, [], BM0, hp0, hpl0),
        AF.af.steps(ts, fs, k, len, p0, lim, gs, BM0, hp0, hpl0), e0)

# Step 1: instantiation (data segment + initial memory)
def u.host.seg(bf: Bool, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +hp0: {U32.is_eq(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), 4294967295) == False{} : Bool},
  +hpl0: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536)) == True{} : Bool},
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.made(Wa.Wasm.memory.init.if(bf, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), [],
    Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{})), Cr.Cir.module.with(prog, regs, funcs, cells)), i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.made(Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.instantiate.made(Wa.Wasm.memory.init.if(bf, Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs,
    Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{})), Cr.Cir.module.with(prog, regs, funcs, cells)), i)):
  match bf:
    case False{}: Inl{e0}
    case True{}:
      +p0 = Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))
      +lim = Wa.Wasm.min(m, 65536)
      +BM0 = Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{})
      u.host.sized(Wa.Wasm.length32(i), prog, regs, funcs, cells, M, MD, B0, mok, i, p0, lim, gs, BM0, hp0, hpl0, f0, x, hx, e0)

def u.host.mem(bm: Bool, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  ebm: {U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), m) == bm : Bool},
  e0: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(bm, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), [], Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.made(Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.instantiate.sized(Wa.Wasm.memory.of.if(bm, Wa.Wasm.Memory{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), Wa.Wasm.min(m, 65536), gs, Wa.Wasm.Bytes.zero{}}),
    Some{Wa.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Cr.Cir.module.with(prog, regs, funcs, cells)), i)):
  match bm:
    case False{}: Inl{e0}
    case True{}:
      +a = Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))
      +p0 = Cr.Cir.pages(a)
      +hle = V.pages.le(U32.sub(a, 1))
      u.host.seg(Wa.Wasm.fits.len(p0, 16, Wa.Wasm.length32(Cr.Cir.bytes(cells))), prog, regs, funcs, cells, M, MD, B0, mok, i, m, gs,
        u.ne.max(p0, 65536, hle, {==}), u.le.min(p0, m, ebm, hle), f0, x, hx, e0)

# Main uniform-fuel theorem on instantiate.valid(True{}, Cir.module.with(...))
def u.host.uniform(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat, +mok: u.MOk(prog, regs, funcs, M, MD, B0),
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, []), i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.made(Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i)):
  +p0 = Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))
  u.host.mem(U32.is_le(p0, m), prog, regs, funcs, cells, M, MD, B0, mok, i, m, gs, f0, x, hx, {==}, e0)

# Uniform-fuel wrappers keeping MD and B0 as variables so 2^32 and 2^20 are never expanded
def u.host.uniform.md(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32, +MD: U32, +B0: Nat,
  vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat}, eB0: {B0 == N.D(20n, 1n) : Nat},
  hokp: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  hokf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  hooms: CS.OomsOk(funcs),
  hregs: N.Le(8n+regs, U32.to_nat(M)),
  hfl: V.funcs.le(funcs, M),
  hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), B0),
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, []), i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.made(Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i)):
  +hp20 = N.le_rw_l(Nat.add(4n, N.D(20n, 1n)), 4n+B0, U32.to_nat(MD),
    Equal.cong(Nat, Nat, z => 4n+z, N.D(20n, 1n), B0, Equal.sym(Nat, B0, N.D(20n, 1n), eB0)),
    u.p20.max(MD, vMD))
  u.host.uniform(prog, regs, funcs, cells, M, MD, B0,
    (hokp, (hokf, (hooms, (hregs, (hfl, (hfn, (hp20, hN))))))),
    i, m, gs, f0, x, hx, e0)

def u.host.uniform.with(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +M: U32,
  hokp: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  hokf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  hooms: CS.OomsOk(funcs),
  hregs: N.Le(8n+regs, U32.to_nat(M)),
  hfl: V.funcs.le(funcs, M),
  hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n)),
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, []), i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.made(Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i)):
  u.host.uniform.md(prog, regs, funcs, cells, M, 4294967295, N.D(20n, 1n), M.val_MAX(), {==},
    hokp, hokf, hooms, hregs, hfl, hfn, hN, i, m, gs, f0, x, hx, e0)

def u.host.uniform.mach(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +f0: Nat, +x: Wa.Wasm.Outcome, hx: u.is_ro(x),
  e0: {Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), m, []), i) == x : Wa.Wasm.Outcome}) ->
  u.HO(x, gs, Wa.Wasm.run.made(Nat.add(41n, u.Fuel(f0, 1n)), Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), m, gs), i)):
  +h20 = N.le_trans(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(Mc.Mach.funcs())), N.D(16n, 1n), N.D(20n, 1n), CS.mach.with.nodes(),
    N.le_rw_r(N.D(16n, 1n), N.D(4n, N.D(16n, 1n)), N.D(20n, 1n), N.D_add(4n, 16n, 20n, 1n, {==}), CS.D.ge(4n, N.D(16n, 1n))))
  u.host.uniform.md(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, 64, 4294967295, N.D(20n, 1n), M.val_MAX(), {==},
    V.mach.ok(), V.mach.funcs.ok(), CS.mach.with.ooms(), Unit{}, V.funcs.le.of(Mc.Mach.funcs(), 64, {==}), Unit{}, h20,
    i, m, gs, f0, x, hx, e0)


# Section 8: Public Layer A theorems (prog_wasm.*, mach_wasm.with.*, mach_wasm.*, halt.*)
# ---------------------------------------------------------------------------------------

# Outcome agreement and discrimination helpers
def u.run.agree(+f1: Nat, +f2: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine,
  +x1: Wa.Wasm.Outcome, +x2: Wa.Wasm.Outcome,
  d1: {MF.done(x1) == True{} : Bool}, d2: {MF.done(x2) == True{} : Bool},
  e1: {Wa.Wasm.run(f1, w, i, eng) == x1 : Wa.Wasm.Outcome},
  e2: {Wa.Wasm.run(f2, w, i, eng) == x2 : Wa.Wasm.Outcome}) -> {x1 == x2 : Wa.Wasm.Outcome}:
  +e1b = MF.run.more(f1, f2, w, i, eng, x1, d1, e1)
  +e2b = MF.run.more(f2, f1, w, i, eng, x2, d2, e2)
  +e2c = {(%Z.add.comm(f2, f1) : {Wa.Wasm.run(_, w, i, eng) == x2 : Wa.Wasm.Outcome}; e2b) :
    {Wa.Wasm.run(Nat.add(f1, f2), w, i, eng) == x2 : Wa.Wasm.Outcome}}
  Equal.trans(Wa.Wasm.Outcome, x1, Wa.Wasm.run(Nat.add(f1, f2), w, i, eng), x2,
    Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(f1, f2), w, i, eng), x1, e1b), e2c)

def u.is_res(x: Wa.Wasm.Outcome) -> Data:
  match x:
    case Wa.Wasm.Outcome.result{_}: Unit
    case _: Empty

def u.res.ne(+o: List<&2, Word(8n)>, +y: Wa.Wasm.Outcome, ny: u.is_res(y) -> Empty,
  e: {Wa.Wasm.Outcome.result{o} == y : Wa.Wasm.Outcome}) -> Empty:
  ny((%e : u.is_res(_); Unit{}))

def u.is_unsup(x: Wa.Wasm.Outcome) -> Data:
  match x:
    case Wa.Wasm.Outcome.unsupported{}: Unit
    case _: Empty

def u.unsup.ne(+y: Wa.Wasm.Outcome, ny: u.is_unsup(y) -> Empty,
  e: {Wa.Wasm.Outcome.unsupported{} == y : Wa.Wasm.Outcome}) -> Empty:
  ny((%e : u.is_unsup(_); Unit{}))

def u.ro.done(x: Wa.Wasm.Outcome, hx: H.is.ro(x)) -> {MF.done(x) == True{} : Bool}:
  match x:
    case Wa.Wasm.Outcome.result{_}: {==}
    case Wa.Wasm.Outcome.out_of_memory{}: {==}
    case Wa.Wasm.Outcome.no_result{}: {==}
    case Wa.Wasm.Outcome.unsupported{}: Empty.absurd({True{} == True{} : Bool}, hx)
    case Wa.Wasm.Outcome.trap{}: Empty.absurd({True{} == True{} : Bool}, hx)
    case Wa.Wasm.Outcome.not_done{}: Empty.absurd({False{} == True{} : Bool}, hx)

def u.ro.to_u(x: Wa.Wasm.Outcome, hx: H.is.ro(x)) -> u.is_ro(x):
  match x:
    case Wa.Wasm.Outcome.result{_}: Unit{}
    case Wa.Wasm.Outcome.out_of_memory{}: Unit{}
    case Wa.Wasm.Outcome.no_result{}: Unit{}
    case Wa.Wasm.Outcome.unsupported{}: hx
    case Wa.Wasm.Outcome.trap{}: hx
    case Wa.Wasm.Outcome.not_done{}: hx

def u.run.of.at(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +f0: Nat,
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  pr: H.HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, gs), i))) ->
  H.HO(x, gs, Wa.Wasm.run(f0, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs})):
  +X = Cr.Cir.module.with(prog, regs, funcs, cells)
  +w = Cr.Wasm.encode(X)
  +rest = {(
    %Equal.sym(Maybe<&2, Wa.Wasm.Module>, Wa.Wasm.decode.module(w), Some{X}, rd) :
      H.HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(_, m, gs), i))
    %Equal.sym(Wa.Wasm.Made, Wa.Wasm.instantiate.decoded(Some{X}, m, gs), Wa.Wasm.instantiate.valid(Wa.Wasm.valid.module(X), X, m, gs), PH.H.inst.dec(X, m, gs)) :
      H.HO(x, gs, Wa.Wasm.run.made(f0, _, i))
    %Equal.sym(Bool, Wa.Wasm.valid.module(X), True{}, val) :
      H.HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(_, X, m, gs), i))
    pr) : H.HO(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i))}
  H.ho.rw(x, gs, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs), i), Wa.Wasm.run(f0, w, i, Wa.Wasm.Engine{m, gs}),
    PH.H.run.eq(f0, w, i, m, gs), rest)

# Polymorphic Layer A theorems over (prog, regs, funcs)
# -----------------------------------------------------

def prog_wasm.host(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)), +hx: H.is.ro(x),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs})):
  H.run.all(n, prog, regs, funcs, cells, i, m, x, gs, MX, MD, small, ok, hFS, hR, hd, hx, rd, val, e)

def prog_wasm.uniform.go(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +M: U32,
  +hokp: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hokf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  +hooms: CS.OomsOk(funcs),
  +hregs: N.Le(8n+regs, U32.to_nat(M)),
  +hfl: V.funcs.le(funcs, M),
  +hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(M)),
  +hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n)),
  +hx: u.is_ro(x),
  +rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  +val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  q0: &f:Nat -> H.HO(x, [], Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, []), i))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs})):
  (+f0, p0) = q0
  +e0 = H.ho.empty(x, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(prog, regs, funcs, cells), m, []), i), p0)
  (Nat.add(41n, u.Fuel(f0, 1n)), gs =>
    u.run.of.at(prog, regs, funcs, cells, i, m, x, gs, Nat.add(41n, u.Fuel(f0, 1n)), rd, val,
      u.host.uniform.with(prog, regs, funcs, cells, M, hokp, hokf, hooms, hregs, hfl, hfn, hN, i, m, gs, f0, x, hx, e0)))

def prog_wasm.uniform(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +okf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  +hooms: CS.OomsOk(funcs),
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hfl: V.funcs.le(funcs, MX),
  +hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(MX)),
  +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n)),
  +hx: H.is.ro(x),
  +rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  +val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs})):
  prog_wasm.uniform.go(prog, regs, funcs, cells, i, m, x, MX, ok, okf, hooms, hR, hfl, hfn, hN, u.ro.to_u(x, hx), rd, val,
    H.host.all(n, prog, regs, funcs, cells, i, m, x, [], MX, MD, small, ok, hFS, hR, hd, hx, e))

def prog_wasm.result.lift(+w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> H.HO(Wa.Wasm.Outcome.result{o}, gs, Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, q) = s
  (f, gs => H.ho.or(Wa.Wasm.Outcome.result{o}, gs, Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}), q(gs)))

def prog_wasm.oom.lift(+w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32,
  s: &f:Nat -> @+gs:List<&2, Bool> -> H.HO(Wa.Wasm.Outcome.out_of_memory{}, gs, Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  (+f, q) = s
  (f, gs => H.ho.oom(gs, Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}), q(gs)))

def prog_wasm.result.all.lift(+w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> H.HO(Wa.Wasm.Outcome.result{o}, [], Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, []}))) ->
  &f:Nat -> {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, q) = s
  (f, H.ho.empty(Wa.Wasm.Outcome.result{o}, Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, []}), q))

def prog_wasm.result(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +okf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  +hooms: CS.OomsOk(funcs),
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hfl: V.funcs.le(funcs, MX),
  +hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(MX)),
  +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n)),
  +rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  +val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  prog_wasm.result.lift(C.Compiler.module.of(prog, regs, funcs, cells), i, m, o,
    prog_wasm.uniform(n, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.result{o}, MX, MD, small, ok, okf, hooms, hFS, hR, hfl, hfn, hd, hN, Unit{}, rd, val, e))

def prog_wasm.oom(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +okf: {V.ok.funcs(funcs, funcs) == True{} : Bool},
  +hooms: CS.OomsOk(funcs),
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hfl: V.funcs.le(funcs, MX),
  +hfn: N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(MX)),
  +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  +hN: N.Le(Nat.add(CS.NS(prog), CS.NFs(funcs)), N.D(20n, 1n)),
  +rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  +val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  prog_wasm.oom.lift(C.Compiler.module.of(prog, regs, funcs, cells), i, m,
    prog_wasm.uniform(n, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.out_of_memory{}, MX, MD, small, ok, okf, hooms, hFS, hR, hfl, hfn, hd, hN, Unit{}, rd, val, e))

def prog_wasm.result.all(+n: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  prog_wasm.result.all.lift(C.Compiler.module.of(prog, regs, funcs, cells), i, m, o,
    H.run.all(n, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.result{o}, [], MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, e))

# Soundness and in_subset helpers
def u.sound.ro(+f: Nat, +N0: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>, +y: Wa.Wasm.Outcome,
  hy: H.is.ro(y), ey: {Cr.Cir.result.with(N0, prog, regs, funcs, cells, i, m) == y : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  q: &f2:Nat -> H.HO(y, gs, Wa.Wasm.run(f2, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}))) ->
  &n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f2, h2) = q
  match h2:
    case Inr{r}:
      (_, r1) = r
      (_, eoom) = r1
      +w = C.Compiler.module.of(prog, regs, funcs, cells)
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      Empty.absurd(&n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        u.res.ne(o, Wa.Wasm.Outcome.out_of_memory{}, z => z, u.run.agree(f, f2, w, i, eng, Wa.Wasm.Outcome.result{o}, Wa.Wasm.Outcome.out_of_memory{}, {==}, {==}, ew, eoom)))
    case Inl{ey2}:
      +w = C.Compiler.module.of(prog, regs, funcs, cells)
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      +eq = u.run.agree(f, f2, w, i, eng, Wa.Wasm.Outcome.result{o}, y, {==}, u.ro.done(y, hy), ew, ey2)
      (N0, Equal.trans(Wa.Wasm.Outcome, Cr.Cir.result.with(N0, prog, regs, funcs, cells, i, m), y, Wa.Wasm.Outcome.result{o}, ey,
        Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, y, eq)))

def u.sound.nd(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  ew: {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  hnd: H.HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(Nat.add(41n, f), w, i, Wa.Wasm.Engine{m, gs}))) -> Empty:
  match hnd:
    case Inl{e1}:
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      +ew2 = {(%Z.add.comm(f, 41n) : {Wa.Wasm.run(_, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome};
        MF.run.more(f, 41n, w, i, eng, Wa.Wasm.Outcome.result{o}, {==}, ew)) :
        {Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}
      u.res.ne(o, Wa.Wasm.Outcome.not_done{}, z => z,
        Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.not_done{},
          Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.result{o}, ew2), e1))
    case Inr{r}:
      (_, r1) = r
      (_, e1) = r1
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      +ew2 = {(%Z.add.comm(f, 41n) : {Wa.Wasm.run(_, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome};
        MF.run.more(f, 41n, w, i, eng, Wa.Wasm.Outcome.result{o}, {==}, ew)) :
        {Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}
      u.res.ne(o, Wa.Wasm.Outcome.out_of_memory{}, z => z,
        Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.out_of_memory{},
          Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.result{o}, ew2), e1))

def u.sound.case(y: Wa.Wasm.Outcome, +f: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  safe: @+n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  +ey: {Cr.Cir.result.with(Nat.add(41n, f), prog, regs, funcs, cells, i, m) == y : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  match y:
    case Wa.Wasm.Outcome.result{+o2}:
      +N0 = {Nat.add(41n, f) : Nat}
      u.sound.ro(f, N0, prog, regs, funcs, cells, i, m, gs, o, Wa.Wasm.Outcome.result{o2}, Unit{}, ey, ew,
        H.run.all(N0, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.result{o2}, gs, MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, ey))
    case Wa.Wasm.Outcome.out_of_memory{}:
      +N0 = {Nat.add(41n, f) : Nat}
      u.sound.ro(f, N0, prog, regs, funcs, cells, i, m, gs, o, Wa.Wasm.Outcome.out_of_memory{}, Unit{}, ey, ew,
        H.run.all(N0, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.out_of_memory{}, gs, MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, ey))
    case Wa.Wasm.Outcome.no_result{}:
      +N0 = {Nat.add(41n, f) : Nat}
      u.sound.ro(f, N0, prog, regs, funcs, cells, i, m, gs, o, Wa.Wasm.Outcome.no_result{}, Unit{}, ey, ew,
        H.run.all(N0, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.no_result{}, gs, MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, ey))
    case Wa.Wasm.Outcome.unsupported{}:
      +N0 = {Nat.add(41n, f) : Nat}
      Empty.absurd(&n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        (%ey : H.is.cir(_); H.result.cir(N0, prog, regs, funcs, cells, i, m)))
    case Wa.Wasm.Outcome.trap{}:
      +N0 = {Nat.add(41n, f) : Nat}
      Empty.absurd(&n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        safe(N0, ey))
    case Wa.Wasm.Outcome.not_done{}:
      +N0 = {Nat.add(41n, f) : Nat}
      Empty.absurd(&n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        u.sound.nd(f, C.Compiler.module.of(prog, regs, funcs, cells), i, m, gs, o, ew,
          H.run.all.nd(N0, prog, regs, funcs, cells, i, m, gs, MX, MD, small, ok, hFS, hR, hd, N0, N.le_add_r(41n, f), N.le_refl(N0), rd, val, ey)))

def prog_wasm.sound(+f: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  safe: @+n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  u.sound.case(Cr.Cir.result.with(Nat.add(41n, f), prog, regs, funcs, cells, i, m), f, prog, regs, funcs, cells, i, m, gs, o, MX, MD, small, ok, hFS, hR, hd, rd, val, safe, {==}, ew)

def u.insub.ro(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +y: Wa.Wasm.Outcome,
  hy: H.is.ro(y), ny: u.is_unsup(y) -> Empty,
  ew: {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  q: &f2:Nat -> H.HO(y, gs, Wa.Wasm.run(f2, w, i, Wa.Wasm.Engine{m, gs}))) -> Empty:
  (+f2, h2) = q
  match h2:
    case Inr{r}:
      (_, r1) = r
      (_, eoom) = r1
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      u.unsup.ne(Wa.Wasm.Outcome.out_of_memory{}, z => z, u.run.agree(f, f2, w, i, eng, Wa.Wasm.Outcome.unsupported{}, Wa.Wasm.Outcome.out_of_memory{}, {==}, {==}, ew, eoom))
    case Inl{ey2}:
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      u.unsup.ne(y, ny, u.run.agree(f, f2, w, i, eng, Wa.Wasm.Outcome.unsupported{}, y, {==}, u.ro.done(y, hy), ew, ey2))

def u.insub.nd(+f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  ew: {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome},
  hnd: H.HO(Wa.Wasm.Outcome.not_done{}, gs, Wa.Wasm.run(Nat.add(41n, f), w, i, Wa.Wasm.Engine{m, gs}))) -> Empty:
  match hnd:
    case Inl{e1}:
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      +ew2 = {(%Z.add.comm(f, 41n) : {Wa.Wasm.run(_, w, i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome};
        MF.run.more(f, 41n, w, i, eng, Wa.Wasm.Outcome.unsupported{}, {==}, ew)) :
        {Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}}
      u.unsup.ne(Wa.Wasm.Outcome.not_done{}, z => z,
        Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.unsupported{}, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.not_done{},
          Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.unsupported{}, ew2), e1))
    case Inr{r}:
      (_, r1) = r
      (_, e1) = r1
      +eng = {Wa.Wasm.Engine{m, gs} : Wa.Wasm.Engine}
      +ew2 = {(%Z.add.comm(f, 41n) : {Wa.Wasm.run(_, w, i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome};
        MF.run.more(f, 41n, w, i, eng, Wa.Wasm.Outcome.unsupported{}, {==}, ew)) :
        {Wa.Wasm.run(Nat.add(41n, f), w, i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}}
      u.unsup.ne(Wa.Wasm.Outcome.out_of_memory{}, z => z,
        Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.unsupported{}, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.out_of_memory{},
          Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.run(Nat.add(41n, f), w, i, eng), Wa.Wasm.Outcome.unsupported{}, ew2), e1))

def u.insub.case(y: Wa.Wasm.Outcome, +f: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  safe: @+n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  ey: {Cr.Cir.result.with(Nat.add(41n, f), prog, regs, funcs, cells, i, m) == y : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  match y:
    case Wa.Wasm.Outcome.result{+o2}:
      +N0 = {Nat.add(41n, f) : Nat}
      +w = C.Compiler.module.of(prog, regs, funcs, cells)
      u.insub.ro(f, w, i, m, gs, Wa.Wasm.Outcome.result{o2}, Unit{}, z => z, ew,
        H.run.all(N0, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.result{o2}, gs, MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, ey))
    case Wa.Wasm.Outcome.out_of_memory{}:
      +N0 = {Nat.add(41n, f) : Nat}
      +w = C.Compiler.module.of(prog, regs, funcs, cells)
      u.insub.ro(f, w, i, m, gs, Wa.Wasm.Outcome.out_of_memory{}, Unit{}, z => z, ew,
        H.run.all(N0, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.out_of_memory{}, gs, MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, ey))
    case Wa.Wasm.Outcome.no_result{}:
      +N0 = {Nat.add(41n, f) : Nat}
      +w = C.Compiler.module.of(prog, regs, funcs, cells)
      u.insub.ro(f, w, i, m, gs, Wa.Wasm.Outcome.no_result{}, Unit{}, z => z, ew,
        H.run.all(N0, prog, regs, funcs, cells, i, m, Wa.Wasm.Outcome.no_result{}, gs, MX, MD, small, ok, hFS, hR, hd, Unit{}, rd, val, ey))
    case Wa.Wasm.Outcome.unsupported{}:
      +N0 = {Nat.add(41n, f) : Nat}
      %ey : H.is.cir(_)
      H.result.cir(N0, prog, regs, funcs, cells, i, m)
    case Wa.Wasm.Outcome.trap{}:
      +N0 = {Nat.add(41n, f) : Nat}
      safe(N0, ey)
    case Wa.Wasm.Outcome.not_done{}:
      +N0 = {Nat.add(41n, f) : Nat}
      +w = C.Compiler.module.of(prog, regs, funcs, cells)
      u.insub.nd(f, w, i, m, gs, ew,
        H.run.all.nd(N0, prog, regs, funcs, cells, i, m, gs, MX, MD, small, ok, hFS, hR, hd, N0, N.le_add_r(41n, f), N.le_refl(N0), rd, val, ey))

def prog_wasm.in_subset(+f: Nat, +prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +MX: U32, +MD: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +ok: {V.ok.stmt.with(funcs, prog, regs) == True{} : Bool},
  +hFS: T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(prog, regs, funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, MX, MD),
  +hR: N.Le(8n+regs, U32.to_nat(MX)), +hd: N.Le(T.dep(prog), U32.to_nat(MD)),
  rd: {Wa.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells))) == Some{Cr.Cir.module.with(prog, regs, funcs, cells)} : Maybe<&2, Wa.Wasm.Module>},
  val: {Wa.Wasm.valid.module(Cr.Cir.module.with(prog, regs, funcs, cells)) == True{} : Bool},
  safe: @+n:Nat -> {Cr.Cir.result.with(n, prog, regs, funcs, cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module.of(prog, regs, funcs, cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  u.insub.case(Cr.Cir.result.with(Nat.add(41n, f), prog, regs, funcs, cells, i, m), f, prog, regs, funcs, cells, i, m, gs, MX, MD, small, ok, hFS, hR, hd, rd, val, safe, {==}, ew)

# Machine specializations at Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs()
# --------------------------------------------------------------------------

# the machine's module, as the laws name it: the rewrites below put it in place
# of its unfolded forms, so no def converts the machine's code
def mach_wasm.mod(+cells: List<&2, Cr.Cir.Cell>) ->
  {C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells) == C.Compiler.module(cells) : List<&2, Word(8n)>}:
  {==}

# module.of unfolded at an abstract program (a short conversion), then put at the machine
def mach_wasm.mod_of(+prog: Cr.Cir.Stmt, +regs: Nat, +funcs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>) ->
  {Cr.Wasm.encode(Cr.Cir.module.with(prog, regs, funcs, cells)) == C.Compiler.module.of(prog, regs, funcs, cells) : List<&2, Word(8n)>}:
  {==}

def mach_wasm.mod_enc(+cells: List<&2, Cr.Cir.Cell>) ->
  {Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)) == C.Compiler.module(cells) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Cr.Wasm.encode(Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells)),
    C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), C.Compiler.module(cells),
    mach_wasm.mod_of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), mach_wasm.mod(cells))

def mach_wasm.host(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome, +gs: List<&2, Bool>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +hx: H.is.ro(x),
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs})):
  %mach_wasm.mod_enc(cells) : &f:Nat -> H.HO(x, gs, Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}))
  H.mach.all(n, cells, i, m, x, gs, small, hx, e)

def mach_wasm.uniform.go(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +hx: u.is_ro(x),
  q0: &f:Nat -> H.HO(x, [], Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), m, []), i))) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs})):
  (+f0, p0) = q0
  +e0 = H.ho.empty(x, Wa.Wasm.run.made(f0, Wa.Wasm.instantiate.valid(True{}, Cr.Cir.module.with(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), m, []), i), p0)
  (Nat.add(41n, u.Fuel(f0, 1n)), gs =>
    {(%mach_wasm.mod(cells) : H.HO(x, gs, Wa.Wasm.run(Nat.add(41n, u.Fuel(f0, 1n)), _, i, Wa.Wasm.Engine{m, gs}));
      u.run.of.at(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m, x, gs, Nat.add(41n, u.Fuel(f0, 1n)),
        CS.mach.with.round(cells, small), V.valid.machine(cells),
        u.host.uniform.mach(cells, i, m, gs, f0, x, hx, e0))) :
      H.HO(x, gs, Wa.Wasm.run(Nat.add(41n, u.Fuel(f0, 1n)), C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs}))})

def mach_wasm.uniform(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +x: Wa.Wasm.Outcome,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +hx: H.is.ro(x),
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == x : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> H.HO(x, gs, Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs})):
  mach_wasm.uniform.go(cells, i, m, x, small, u.ro.to_u(x, hx),
    H.host.all(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m, x, [], 64, 4096, small,
      V.mach.ok(), H.mach.hFS(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), H.mach.hR(), H.mach.hd(), hx, e))

def mach_wasm.result(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  prog_wasm.result.lift(C.Compiler.module(cells), i, m, o, mach_wasm.uniform(n, cells, i, m, Wa.Wasm.Outcome.result{o}, small, Unit{}, e))

def mach_wasm.oom(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  prog_wasm.oom.lift(C.Compiler.module(cells), i, m, mach_wasm.uniform(n, cells, i, m, Wa.Wasm.Outcome.out_of_memory{}, small, Unit{}, e))

def mach_wasm.result.all(+n: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  e: {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  prog_wasm.result.all.lift(C.Compiler.module(cells), i, m, o, mach_wasm.host(n, cells, i, m, Wa.Wasm.Outcome.result{o}, [], small, Unit{}, e))

def mach_wasm.sound(+f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  safe: @+n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  +ew2 = {(%Equal.sym(List<&2, Word(8n)>, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), C.Compiler.module(cells), mach_wasm.mod(cells)) :
    {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; ew) :
    {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}
  prog_wasm.sound(f, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m, gs, o, 64, 4096, small,
    V.mach.ok(), H.mach.hFS(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), H.mach.hR(), H.mach.hd(),
    CS.mach.with.round(cells, small), V.valid.machine(cells), safe, ew2)

def mach_wasm.in_subset(+f: Nat, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  safe: @+n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  ew: {Wa.Wasm.run(f, C.Compiler.module(cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  +ew2 = {(%Equal.sym(List<&2, Word(8n)>, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), C.Compiler.module(cells), mach_wasm.mod(cells)) :
    {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; ew) :
    {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}}
  prog_wasm.in_subset(f, Mc.Mach.code(), Mc.Mach.regs(), Mc.Mach.funcs(), cells, i, m, gs, 64, 4096, small,
    V.mach.ok(), H.mach.hFS(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), H.mach.hR(), H.mach.hd(),
    CS.mach.with.round(cells, small), V.valid.machine(cells), safe, ew2)

# Halt module laws
# ----------------

def halt.no_result(+f: Nat, +s: U32, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine, +o: List<&2, Word(8n)>,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.halt(s), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) -> Empty:
  PH.halt.no_result.proof(f, s, i, eng, o, ns, e)

def halt.oom(+i: List<&2, Word(8n)>, +m: U32) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.halt(1), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  PH.halt.oom.proof(i, m)

def halt.in_subset(+f: Nat, +s: U32, +i: List<&2, Word(8n)>, +eng: Wa.Wasm.Engine,
  ns: {U32.is_eq(s, 0) == False{} : Bool},
  e: {Wa.Wasm.run(f, C.Compiler.halt(s), i, eng) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}) -> Empty:
  PH.halt.in_subset.proof(f, s, i, eng, ns, e)


# Section 9: Codegen Layer A theorems (cg_wasm.*)
# -----------------------------------------------

# Scaling and depth-from-NS arithmetic (symbolic, zero unary expansion)
def u.scale(n: Nat, +B: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: Nat.add(B, u.scale(p, B))

def u.scale.add(a: Nat, +b: Nat, +B: Nat) ->
  {u.scale(Nat.add(a, b), B) == Nat.add(u.scale(a, B), u.scale(b, B)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(B, u.scale(Nat.add(p, b), B)),
        Nat.add(B, Nat.add(u.scale(p, B), u.scale(b, B))),
        Nat.add(Nat.add(B, u.scale(p, B)), u.scale(b, B)),
        Equal.cong(Nat, Nat, v => Nat.add(B, v), u.scale(Nat.add(p, b), B),
          Nat.add(u.scale(p, B), u.scale(b, B)), u.scale.add(p, b, B)),
        Equal.sym(Nat, Nat.add(Nat.add(B, u.scale(p, B)), u.scale(b, B)),
          Nat.add(B, Nat.add(u.scale(p, B), u.scale(b, B))), Z.add.assoc(B, u.scale(p, B), u.scale(b, B))))

def u.scale.mono(a: Nat, b: Nat, +B: Nat, h: N.Le(a, b)) -> N.Le(u.scale(a, B), u.scale(b, B)):
  match a b:
    case 0n b: N.le_zero(u.scale(b, B))
    case 1n+p 0n: Empty.absurd(N.Le(u.scale(1n+p, B), 0n), h)
    case 1n+(+p) 1n+(+q): N.add_mono(B, B, u.scale(p, B), u.scale(q, B), N.le_refl(B), u.scale.mono(p, q, B, h))

def u.scale.ge(n: Nat, +B: Nat, +h1: N.Le(1n, B)) -> N.Le(n, u.scale(n, B)):
  match n:
    case 0n: Unit{}
    case 1n+(+p): N.add_mono(1n, B, p, u.scale(p, B), h1, u.scale.ge(p, B, h1))

def u.scale.ge1(n: Nat, +B: Nat, h: N.Le(1n, n)) -> N.Le(B, u.scale(n, B)):
  match n:
    case 0n: Empty.absurd(N.Le(B, 0n), h)
    case 1n+p: N.le_add_r(B, u.scale(p, B))

def u.scale.one(+B: Nat) -> {u.scale(1n, B) == B : Nat}:
  N.add_zero(B)

def u.scale.d2(m: Nat, +k: Nat, +u: Nat, +eu: {1n == u : Nat}) ->
  {u.scale(N.D(m, u), N.D(k, u)) == N.D(Nat.add(m, k), u) : Nat}:
  match m:
    case 0n:
      %eu : {u.scale(_, N.D(k, u)) == N.D(k, u) : Nat}
      u.scale.one(N.D(k, u))
    case 1n+(+q):
      +e1 : {N.D(1n+q, u) == Nat.add(N.D(q, u), N.D(q, u)) : Nat} =
        Equal.sym(Nat, Nat.add(N.D(q, u), N.D(q, u)), N.D(1n+q, u), CV.d_plus_d(u, q))
      +ih = u.scale.d2(q, k, u, eu)
      +e2 = Equal.cong(Nat, Nat, v => u.scale(v, N.D(k, u)), N.D(1n+q, u), Nat.add(N.D(q, u), N.D(q, u)), e1)
      +e3 = u.scale.add(N.D(q, u), N.D(q, u), N.D(k, u))
      +e4 = Equal.trans(Nat, Nat.add(u.scale(N.D(q, u), N.D(k, u)), u.scale(N.D(q, u), N.D(k, u))),
        Nat.add(N.D(Nat.add(q, k), u), N.D(Nat.add(q, k), u)), N.D(1n+Nat.add(q, k), u),
        Equal.trans(Nat, Nat.add(u.scale(N.D(q, u), N.D(k, u)), u.scale(N.D(q, u), N.D(k, u))),
          Nat.add(N.D(Nat.add(q, k), u), u.scale(N.D(q, u), N.D(k, u))),
          Nat.add(N.D(Nat.add(q, k), u), N.D(Nat.add(q, k), u)),
          Equal.cong(Nat, Nat, v => Nat.add(v, u.scale(N.D(q, u), N.D(k, u))), u.scale(N.D(q, u), N.D(k, u)), N.D(Nat.add(q, k), u), ih),
          Equal.cong(Nat, Nat, v => Nat.add(N.D(Nat.add(q, k), u), v), u.scale(N.D(q, u), N.D(k, u)), N.D(Nat.add(q, k), u), ih)),
        CV.d_plus_d(u, Nat.add(q, k)))
      Equal.trans(Nat, u.scale(N.D(1n+q, u), N.D(k, u)), u.scale(Nat.add(N.D(q, u), N.D(q, u)), N.D(k, u)),
        N.D(1n+Nat.add(q, k), u), e2,
        Equal.trans(Nat, u.scale(Nat.add(N.D(q, u), N.D(q, u)), N.D(k, u)),
          Nat.add(u.scale(N.D(q, u), N.D(k, u)), u.scale(N.D(q, u), N.D(k, u))),
          N.D(1n+Nat.add(q, k), u), e3, e4))

def u.mul12.le(n: Nat) -> N.Le(Nat.mul(n, 12n), Nat.add(N.D(3n, n), N.D(2n, n))):
  match n:
    case 0n: Unit{}
    case 1n+(+p):
      +e : {Nat.add(8n+N.D(3n, p), 4n+N.D(2n, p)) == 12n+Nat.add(N.D(3n, p), N.D(2n, p)) : Nat} =
        Equal.cong(Nat, Nat, v => 8n+v, Nat.add(N.D(3n, p), 4n+N.D(2n, p)), 4n+Nat.add(N.D(3n, p), N.D(2n, p)),
          CS.shk(N.D(3n, p), 4n, N.D(2n, p)))
      N.le_rw_r(12n+Nat.mul(p, 12n), 12n+Nat.add(N.D(3n, p), N.D(2n, p)), Nat.add(8n+N.D(3n, p), 4n+N.D(2n, p)),
        Equal.sym(Nat, Nat.add(8n+N.D(3n, p), 4n+N.D(2n, p)), 12n+Nat.add(N.D(3n, p), N.D(2n, p)), e),
        N.add_mono(12n, 12n, Nat.mul(p, 12n), Nat.add(N.D(3n, p), N.D(2n, p)), N.le_refl(12n), u.mul12.le(p)))

def u.add1.ge1(+a: Nat) -> N.Le(1n, Nat.add(a, 1n)):
  N.le_add_l(a, 1n)

def u.add1.r(+a: Nat, +b: Nat, h: N.Le(1n, b)) -> N.Le(1n, Nat.add(a, b)):
  N.le_trans(1n, b, Nat.add(a, b), h, N.le_add_l(a, b))

def u.add_comm_le(+a: Nat, +b: Nat, +c: Nat, h: N.Le(Nat.add(a, b), c)) -> N.Le(Nat.add(b, a), c):
  N.le_rw_l(Nat.add(a, b), Nat.add(b, a), c, Z.add.comm(a, b), h)

# Bounding rem in every Cir.Stmt.arm gives T.dep(s) <= u.scale(CS.NS(s), B)
def u.RemLe(+R: Nat, s: Cr.Cir.Stmt) -> Data:
  match s:
    case Cr.Cir.Stmt.seq{a, b}: S.P2(u.RemLe(R, a), u.RemLe(R, b))
    case Cr.Cir.Stmt.if{_, t, e}: S.P2(u.RemLe(R, t), u.RemLe(R, e))
    case Cr.Cir.Stmt.arm{inner, body, rem}: S.P2(N.Le(rem, R), S.P2(u.RemLe(R, inner), u.RemLe(R, body)))
    case Cr.Cir.Stmt.switch_end{inner, other}: S.P2(u.RemLe(R, inner), u.RemLe(R, other))
    case Cr.Cir.Stmt.while{_, body}: u.RemLe(R, body)
    case _: Unit

def u.RemLeList(+R: Nat, ss: List<&2, Cr.Cir.Stmt>) -> Data:
  match ss:
    case Nil{}: Unit
    case Con{s, rest}: S.P2(u.RemLe(R, s), u.RemLeList(R, rest))

def u.rem.do(+R: Nat, ss: List<&2, Cr.Cir.Stmt>, h: u.RemLeList(R, ss)) -> u.RemLe(R, Mc.M.do(ss)):
  match ss:
    case Nil{}: Unit{}
    case Con{_, rest}:
      (h1, hr) = h
      (h1, u.rem.do(R, rest, hr))

def u.rem.wrap(+R: Nat, cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +rem: Nat,
  +hrem: N.Le(rem, R), hi: u.RemLe(R, inner), hcs: u.RemLeList(R, cases)) ->
  u.RemLe(R, Mc.M.switch.wrap(cases, inner, rem)):
  match cases:
    case Nil{}: hi
    case Con{s, rest}:
      (hs, hrest) = hcs
      u.rem.wrap(R, rest, Cr.Cir.Stmt.arm{inner, s, rem}, Nat.sub(rem, 1n),
        N.le_trans(Nat.sub(rem, 1n), rem, R, CV.le_sub(rem, 1n), hrem),
        (hrem, (hi, hs)), hrest)

def u.rem.switch(+R: Nat, +e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>, +other: Cr.Cir.Stmt,
  hlen: N.Le(List.length(&2, Cr.Cir.Stmt, cases), R), hcs: u.RemLeList(R, cases), ho: u.RemLe(R, other)) ->
  u.RemLe(R, Mc.M.switch(e, cases, other)):
  (u.rem.wrap(R, cases, Cr.Cir.Stmt.br_table{e, List.length(&2, Cr.Cir.Stmt, cases)}, List.length(&2, Cr.Cir.Stmt, cases), hlen, Unit{}, hcs), ho)

def u.rem.dep(+B: Nat, +R: Nat, s: Cr.Cir.Stmt, +h4: N.Le(4n, B), +hR: N.Le(1n+R, B), h: u.RemLe(R, s)) ->
  N.Le(T.dep(s), u.scale(CS.NS(s), B)):
  match s:
    case Cr.Cir.Stmt.nop{}: Unit{}
    case Cr.Cir.Stmt.set{_, e}: N.le_zero(u.scale(Nat.add(CS.NE(e), 1n), B))
    case Cr.Cir.Stmt.store{_, c, v}: N.le_zero(u.scale(Nat.add(CS.NE(c), Nat.add(1n, Nat.add(CS.NE(v), 1n))), B))
    case Cr.Cir.Stmt.alloc{_}:
      N.le_trans(2n, 4n, Nat.add(B, 0n), Unit{}, N.le_trans(4n, B, Nat.add(B, 0n), h4, N.le_add_r(B, 0n)))
    case Cr.Cir.Stmt.make{_, +f0, +f1, +f2, +f3}:
      +h1 : N.Le(1n, CS.NS(Cr.Cir.Stmt.make{0n, f0, f1, f2, f3})) =
        u.add1.r(CS.NE(f0), Nat.add(CS.NE(f1), Nat.add(CS.NE(f2), Nat.add(CS.NE(f3), 1n))),
          u.add1.r(CS.NE(f1), Nat.add(CS.NE(f2), Nat.add(CS.NE(f3), 1n)),
            u.add1.r(CS.NE(f2), Nat.add(CS.NE(f3), 1n), u.add1.ge1(CS.NE(f3)))))
      N.le_trans(2n, 4n, u.scale(CS.NS(Cr.Cir.Stmt.make{0n, f0, f1, f2, f3}), B), Unit{},
        N.le_trans(4n, B, u.scale(CS.NS(Cr.Cir.Stmt.make{0n, f0, f1, f2, f3}), B), h4,
          u.scale.ge1(CS.NS(Cr.Cir.Stmt.make{0n, f0, f1, f2, f3}), B, h1)))
    case Cr.Cir.Stmt.release{c}: N.le_zero(u.scale(Nat.add(CS.NE(c), 1n), B))
    case Cr.Cir.Stmt.emit{+v}:
      N.le_trans(4n, B, u.scale(1n+Nat.add(CS.NE(v), 1n), B), h4,
        u.scale.ge1(1n+Nat.add(CS.NE(v), 1n), B, N.le_zero(Nat.add(CS.NE(v), 1n))))
    case Cr.Cir.Stmt.seq{+a, +b}:
      (ha, hb) = h
      N.le_rw_r(Nat.add(T.dep(a), T.dep(b)), Nat.add(u.scale(CS.NS(a), B), u.scale(CS.NS(b), B)),
        u.scale(Nat.add(CS.NS(a), CS.NS(b)), B),
        Equal.sym(Nat, u.scale(Nat.add(CS.NS(a), CS.NS(b)), B), Nat.add(u.scale(CS.NS(a), B), u.scale(CS.NS(b), B)),
          u.scale.add(CS.NS(a), CS.NS(b), B)),
        N.add_mono(T.dep(a), u.scale(CS.NS(a), B), T.dep(b), u.scale(CS.NS(b), B),
          u.rem.dep(B, R, a, h4, hR, ha), u.rem.dep(B, R, b, h4, hR, hb)))
    case Cr.Cir.Stmt.if{+c, +t, +e}:
      (ht, he) = h
      +hs : N.Le(1n+Nat.add(CS.NS(t), CS.NS(e)), CS.NS(Cr.Cir.Stmt.if{c, t, e})) =
        N.le_trans(1n+Nat.add(CS.NS(t), CS.NS(e)), Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)),
          Nat.add(Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), 1n),
          N.le_rw_l(Nat.add(1n+CS.NS(t), CS.NS(e)), 1n+Nat.add(CS.NS(t), CS.NS(e)),
            Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), {==},
            N.add_mono(1n+CS.NS(t), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e), CS.NS(e),
              N.le_trans(1n+CS.NS(t), Nat.add(CS.NE(c), 1n+CS.NS(t)), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n),
                N.le_add_l(CS.NE(c), 1n+CS.NS(t)), N.le_add_r(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n)),
              N.le_refl(CS.NS(e)))),
          N.le_add_r(Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(t)), 1n), CS.NS(e)), 1n))
      +h1 : N.Le(2n+Nat.add(T.dep(t), T.dep(e)), Nat.add(B, Nat.add(u.scale(CS.NS(t), B), u.scale(CS.NS(e), B)))) =
        N.add_mono(2n, B, Nat.add(T.dep(t), T.dep(e)), Nat.add(u.scale(CS.NS(t), B), u.scale(CS.NS(e), B)),
          N.le_trans(2n, 4n, B, Unit{}, h4),
          N.add_mono(T.dep(t), u.scale(CS.NS(t), B), T.dep(e), u.scale(CS.NS(e), B),
            u.rem.dep(B, R, t, h4, hR, ht), u.rem.dep(B, R, e, h4, hR, he)))
      N.le_trans(2n+Nat.add(T.dep(t), T.dep(e)), u.scale(1n+Nat.add(CS.NS(t), CS.NS(e)), B),
        u.scale(CS.NS(Cr.Cir.Stmt.if{c, t, e}), B),
        N.le_rw_r(2n+Nat.add(T.dep(t), T.dep(e)), Nat.add(B, Nat.add(u.scale(CS.NS(t), B), u.scale(CS.NS(e), B))),
          Nat.add(B, u.scale(Nat.add(CS.NS(t), CS.NS(e)), B)),
          Equal.cong(Nat, Nat, v => Nat.add(B, v), Nat.add(u.scale(CS.NS(t), B), u.scale(CS.NS(e), B)),
            u.scale(Nat.add(CS.NS(t), CS.NS(e)), B),
            Equal.sym(Nat, u.scale(Nat.add(CS.NS(t), CS.NS(e)), B), Nat.add(u.scale(CS.NS(t), B), u.scale(CS.NS(e), B)),
              u.scale.add(CS.NS(t), CS.NS(e), B))), h1),
        u.scale.mono(1n+Nat.add(CS.NS(t), CS.NS(e)), CS.NS(Cr.Cir.Stmt.if{c, t, e}), B, hs))
    case Cr.Cir.Stmt.br_table{+e, +n}:
      +h1 : N.Le(1n+n, Nat.add(Nat.add(CS.NE(e), n), 1n)) =
        N.le_rw_r(1n+n, Nat.add(1n, Nat.add(CS.NE(e), n)), Nat.add(Nat.add(CS.NE(e), n), 1n),
          Z.add.comm(1n, Nat.add(CS.NE(e), n)),
          N.add_mono(1n, 1n, n, Nat.add(CS.NE(e), n), N.le_refl(1n), N.le_add_l(CS.NE(e), n)))
      N.le_trans(1n+n, Nat.add(Nat.add(CS.NE(e), n), 1n), u.scale(Nat.add(Nat.add(CS.NE(e), n), 1n), B), h1,
        u.scale.ge(Nat.add(Nat.add(CS.NE(e), n), 1n), B, N.le_trans(1n, 4n, B, Unit{}, h4)))
    case Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      (hrm, (hi, hb)) = h
      +h1 : N.Le(Nat.add(1n+rem, Nat.add(T.dep(inner), T.dep(body))), Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B)))) =
        N.add_mono(1n+rem, B, Nat.add(T.dep(inner), T.dep(body)), Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B)),
          N.le_trans(1n+rem, 1n+R, B, hrm, hR),
          N.add_mono(T.dep(inner), u.scale(CS.NS(inner), B), T.dep(body), u.scale(CS.NS(body), B),
            u.rem.dep(B, R, inner, h4, hR, hi), u.rem.dep(B, R, body, h4, hR, hb)))
      +e1 : {u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(body)), 1n), B) ==
             Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B))) : Nat} =
        Equal.trans(Nat, u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(body)), 1n), B),
          u.scale(1n+Nat.add(CS.NS(inner), CS.NS(body)), B),
          Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B))),
          Equal.cong(Nat, Nat, v => u.scale(v, B), Nat.add(Nat.add(CS.NS(inner), CS.NS(body)), 1n),
            1n+Nat.add(CS.NS(inner), CS.NS(body)), Z.add.comm(Nat.add(CS.NS(inner), CS.NS(body)), 1n)),
          Equal.cong(Nat, Nat, v => Nat.add(B, v), u.scale(Nat.add(CS.NS(inner), CS.NS(body)), B),
            Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B)), u.scale.add(CS.NS(inner), CS.NS(body), B)))
      N.le_rw_r(1n+Nat.add(rem, Nat.add(T.dep(inner), T.dep(body))),
        Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B))),
        u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(body)), 1n), B),
        Equal.sym(Nat, u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(body)), 1n), B),
          Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B))), e1),
        N.le_rw_l(Nat.add(1n+rem, Nat.add(T.dep(inner), T.dep(body))), 1n+Nat.add(rem, Nat.add(T.dep(inner), T.dep(body))),
          Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(body), B))),
          Z.add.assoc(1n, rem, Nat.add(T.dep(inner), T.dep(body))), h1))
    case Cr.Cir.Stmt.switch_end{+inner, +other}:
      (hi, ho) = h
      +h1 : N.Le(1n+Nat.add(T.dep(inner), T.dep(other)), Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B)))) =
        N.add_mono(1n, B, Nat.add(T.dep(inner), T.dep(other)), Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B)),
          N.le_trans(1n, 4n, B, Unit{}, h4),
          N.add_mono(T.dep(inner), u.scale(CS.NS(inner), B), T.dep(other), u.scale(CS.NS(other), B),
            u.rem.dep(B, R, inner, h4, hR, hi), u.rem.dep(B, R, other, h4, hR, ho)))
      +e1 : {u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(other)), 1n), B) ==
             Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B))) : Nat} =
        Equal.trans(Nat, u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(other)), 1n), B),
          u.scale(1n+Nat.add(CS.NS(inner), CS.NS(other)), B),
          Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B))),
          Equal.cong(Nat, Nat, v => u.scale(v, B), Nat.add(Nat.add(CS.NS(inner), CS.NS(other)), 1n),
            1n+Nat.add(CS.NS(inner), CS.NS(other)), Z.add.comm(Nat.add(CS.NS(inner), CS.NS(other)), 1n)),
          Equal.cong(Nat, Nat, v => Nat.add(B, v), u.scale(Nat.add(CS.NS(inner), CS.NS(other)), B),
            Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B)), u.scale.add(CS.NS(inner), CS.NS(other), B)))
      N.le_rw_r(1n+Nat.add(T.dep(inner), T.dep(other)),
        Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B))),
        u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(other)), 1n), B),
        Equal.sym(Nat, u.scale(Nat.add(Nat.add(CS.NS(inner), CS.NS(other)), 1n), B),
          Nat.add(B, Nat.add(u.scale(CS.NS(inner), B), u.scale(CS.NS(other), B))), e1), h1)
    case Cr.Cir.Stmt.while{+c, +body}:
      +hs : N.Le(1n+CS.NS(body), CS.NS(Cr.Cir.Stmt.while{c, body})) =
        N.le_trans(1n+CS.NS(body), Nat.add(CS.NE(c), 1n+CS.NS(body)), CS.NS(Cr.Cir.Stmt.while{c, body}),
          N.le_add_l(CS.NE(c), 1n+CS.NS(body)),
          N.le_trans(Nat.add(CS.NE(c), 1n+CS.NS(body)), Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n),
            Nat.add(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n), 1n),
            N.le_add_r(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n),
            N.le_add_r(Nat.add(Nat.add(CS.NE(c), 1n+CS.NS(body)), 1n), 1n)))
      +h1 : N.Le(2n+T.dep(body), u.scale(1n+CS.NS(body), B)) =
        N.add_mono(2n, B, T.dep(body), u.scale(CS.NS(body), B), N.le_trans(2n, 4n, B, Unit{}, h4),
          u.rem.dep(B, R, body, h4, hR, h))
      N.le_trans(2n+T.dep(body), u.scale(1n+CS.NS(body), B), u.scale(CS.NS(Cr.Cir.Stmt.while{c, body}), B),
        h1, u.scale.mono(1n+CS.NS(body), CS.NS(Cr.Cir.Stmt.while{c, body}), B, hs))
    case Cr.Cir.Stmt.call{_, +args, +dsts, _}:
      +h1 : N.Le(1n, CS.NS(Cr.Cir.Stmt.call{0, args, dsts, False{}})) =
        u.add1.r(CS.NEs(args), 1n+Nat.add(List.length(&2, Nat, dsts), 1n), N.le_zero(Nat.add(List.length(&2, Nat, dsts), 1n)))
      N.le_trans(2n, 4n, u.scale(CS.NS(Cr.Cir.Stmt.call{0, args, dsts, False{}}), B), Unit{},
        N.le_trans(4n, B, u.scale(CS.NS(Cr.Cir.Stmt.call{0, args, dsts, False{}}), B), h4,
          u.scale.ge1(CS.NS(Cr.Cir.Stmt.call{0, args, dsts, False{}}), B, h1)))
    case Cr.Cir.Stmt.halt{_}:
      N.le_trans(2n, 4n, Nat.add(B, 0n), Unit{}, N.le_trans(4n, B, Nat.add(B, 0n), h4, N.le_add_r(B, 0n)))

# u.RemLe(252n, ...) for all Codegen statement builders
def u.rem.dec_list(+R: Nat, rs: List<&2, Nat>) -> u.RemLe(R, Cg.Cg.dec_list(rs)):
  match rs:
    case Nil{}: Unit{}
    case Con{_, rest}: (Unit{}, u.rem.dec_list(R, rest))

def u.rem.dec_params(+R: Nat, k: Nat) -> u.RemLe(R, Cg.Cg.dec_params(k)):
  match k:
    case 0n: Unit{}
    case 1n+p: (Unit{}, u.rem.dec_params(R, p))

def u.rem.stuck(+R: Nat, +k: Nat, +owned: List<&2, Nat>) -> u.RemLe(R, Cg.Cg.stuck(k, owned)):
  (u.rem.dec_list(R, owned), (u.rem.dec_params(R, k), (Unit{}, (Unit{}, Unit{}))))

def u.rem.build_self_apps(+R: Nat, +k: Nat, +qmask: U32, i: Nat, +ta: Nat) -> u.RemLe(R, Cg.Cg.build_self_apps(k, qmask, i, ta)):
  match i:
    case 0n: Unit{}
    case 1n+p: (u.rem.build_self_apps(R, k, qmask, p, ta), (Unit{}, (Unit{}, Unit{})))

def u.rem.bail(+R: Nat, ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>) -> u.RemLe(R, Cg.Cg.bail(ctx, owned)):
  match ctx:
    case Cg.Cg.Ctx{_, _, _, +k, +qmask, _, _, _, _, _, _}:
      (u.rem.dec_list(R, owned),
        (((Unit{}, (Unit{}, Unit{})),
          (Unit{}, (u.rem.build_self_apps(R, k, qmask, k, Cg.Cg.r.ta(k)), (Unit{}, (Unit{}, (Unit{}, Unit{})))))),
         Unit{}))

def u.rem.ret_val(+R: Nat, +k: Nat, +owned: List<&2, Nat>, +rval: Nat) -> u.RemLe(R, Cg.Cg.ret_val(k, owned, rval)):
  (Unit{}, (u.rem.dec_list(R, owned), (u.rem.dec_params(R, k), (Unit{}, (Unit{}, Unit{})))))

def u.rem.ret_eval(+R: Nat, +k: Nat, +owned: List<&2, Nat>, +reval: Nat) -> u.RemLe(R, Cg.Cg.ret_eval(k, owned, reval)):
  (Unit{}, (u.rem.dec_list(R, owned), (u.rem.dec_params(R, k), (Unit{}, (Unit{}, Unit{})))))

def u.rem.assign_params(+R: Nat, rs: List<&2, Nat>, +i: Nat) -> u.RemLe(R, Cg.Cg.assign_params(rs, i)):
  match rs:
    case Nil{}: Unit{}
    case Con{_, rest}: (Unit{}, u.rem.assign_params(R, rest, 1n+i))

def u.rem.build_apps_regs(+R: Nat, args: List<&2, Cg.Cg.Arg>, rs: List<&2, Nat>, +dst: Nat) ->
  u.RemLe(R, Cg.Cg.build_apps_regs(args, rs, dst)):
  match args rs:
    case Con{Cg.Cg.Arg{_, _}, rargs} Con{_, rrs}: (Unit{}, u.rem.build_apps_regs(R, rargs, rrs, dst))
    case Nil{} _: Unit{}
    case Con{_, _} Nil{}: Unit{}

def u.rem.read_bool(+R: Nat, +r: Nat, +dst: Nat) -> u.RemLe(R, Mc.M.read_bool(r, dst)):
  (Unit{}, (Unit{}, (((Unit{}, ((Unit{}, (Unit{}, Unit{})), Unit{})), Unit{}), Unit{})))

def u.MStmtRem(+R: Nat, m: Maybe<&2, Cr.Cir.Stmt>) -> Data:
  match m:
    case None{}: Unit
    case Some{s}: u.RemLe(R, s)

def u.rem.emit_prim1.go(+R: Nat, n: Nat, +r0: Nat, +dst: Nat, +ta: Nat, +bail: Cr.Cir.Stmt, +hb: u.RemLe(R, bail)) ->
  u.MStmtRem(R, Cg.Cg.emit_prim1.go(n, r0, dst, ta, bail)):
  match n:
    case 0n: Unit{}
    case 1n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 2n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 3n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 4n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 5n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 6n: ((Unit{}, (Unit{}, Unit{})), hb)
    case 7n: ((Unit{}, ((Unit{}, Unit{}), (Unit{}, Unit{}))), hb)
    case 8n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 9n: ((Unit{}, (Unit{}, Unit{})), hb)
    case 10n: ((Unit{}, ((Unit{}, Unit{}), (Unit{}, Unit{}))), hb)
    case 11n: (u.rem.read_bool(R, r0, ta), (((Unit{}, (Unit{}, Unit{})), hb), Unit{}))
    case 12n+_: Unit{}

def u.rem.emit_prim1(+R: Nat, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +pid: U32, +r0: Nat, +dst: Nat) ->
  u.MStmtRem(R, Cg.Cg.emit_prim1(ctx, owned, pid, r0, dst)):
  u.rem.emit_prim1.go(R, U32.to_nat(pid), r0, dst, Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)),
    Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, owned)]), (Unit{}, (u.rem.bail(R, ctx, owned), Unit{})))

def u.rem.emit_prim2.hi(+R: Nat, n: Nat, +r0: Nat, +r1: Nat, +dst: Nat, +ta: Nat, +tb: Nat, +tc: Nat,
  +bail: Cr.Cir.Stmt, +hb: u.RemLe(R, bail)) ->
  u.MStmtRem(R, Cg.Cg.emit_prim2.hi(n, r0, r1, dst, ta, tb, tc, bail)):
  match n:
    case 0n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 1n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 2n: ((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb)
    case 3n: ((Unit{}, (Unit{}, ((((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))), hb), Unit{}))), hb)
    case 4n: ((Unit{}, (Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))))), hb)
    case 5n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 6n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 7n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 8n: ((Unit{}, (Unit{}, ((Unit{}, ((Unit{}, Unit{}), Unit{})), (Unit{}, (Unit{}, Unit{}))))), hb)
    case 9n: ((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))), hb)
    case 10n:
      (Unit{}, (Unit{}, (Unit{},
        (((((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))), Unit{}), (Unit{}, (Unit{}, Unit{}))),
         (((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb), Unit{})))))
    case 11n: (u.rem.read_bool(R, r0, ta), (u.rem.read_bool(R, r1, tb), (((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb), Unit{})))
    case 12n: (u.rem.read_bool(R, r0, ta), (u.rem.read_bool(R, r1, tb), (((Unit{}, (Unit{}, (Unit{}, Unit{}))), hb), Unit{})))
    case 13n+_: Unit{}

def u.rem.emit_prim2.go(+R: Nat, n: Nat, +r0: Nat, +r1: Nat, +dst: Nat, +ta: Nat, +tb: Nat, +tc: Nat,
  +bail: Cr.Cir.Stmt, +hb: u.RemLe(R, bail)) ->
  u.MStmtRem(R, Cg.Cg.emit_prim2.go(n, r0, r1, dst, ta, tb, tc, bail)):
  match n:
    case 0n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 1n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 2n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 3n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 4n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 5n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 6n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 7n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 8n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 9n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 10n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 11n: ((Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))), hb)
    case 12n+p: u.rem.emit_prim2.hi(R, p, r0, r1, dst, ta, tb, tc, bail, hb)

def u.rem.emit_prim2(+R: Nat, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +pid: U32, +r0: Nat, +r1: Nat, +dst: Nat) ->
  u.MStmtRem(R, Cg.Cg.emit_prim2(ctx, owned, pid, r0, r1, dst)):
  +k = Cg.Cg.ctx.arity(ctx)
  u.rem.emit_prim2.go(R, U32.to_nat(U32.sub(pid, 12)), r0, r1, dst, Cg.Cg.r.ta(k), Cg.Cg.r.tb(k), Cg.Cg.r.tc(k),
    Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, owned)]),
    (Unit{}, (Unit{}, (u.rem.bail(R, ctx, owned), Unit{}))))

def u.OutRem(+R: Nat, o: Cg.Cg.Out) -> Data:
  match o:
    case Cg.Cg.Out{s, _, _, _, _, _, _}: u.RemLe(R, s)

def u.MOutRem(+R: Nat, m: Maybe<&2, Cg.Cg.Out>) -> Data:
  match m:
    case None{}: Unit
    case Some{o}: u.OutRem(R, o)

def u.MArgsRem(+R: Nat, m: Maybe<&2, Cg.Cg.ArgsOut>) -> Data:
  match m:
    case None{}: Unit
    case Some{Cg.Cg.ArgsOut{s, _, _, _, _, _, _}}: u.RemLe(R, s)

def u.EResRem(+R: Nat, r: Cg.Cg.ERes) -> Data:
  match r:
    case Cg.Cg.ERes.one{m}: u.MOutRem(R, m)
    case Cg.Cg.ERes.args{m}: u.MArgsRem(R, m)

def u.eres.out.rem(+R: Nat, r: Cg.Cg.ERes, h: u.EResRem(R, r)) -> u.MOutRem(R, Cg.Cg.eres.out(r)):
  match r:
    case Cg.Cg.ERes.one{_}: h
    case Cg.Cg.ERes.args{_}: Unit{}

def u.eres.args.rem(+R: Nat, r: Cg.Cg.ERes, h: u.EResRem(R, r)) -> u.MArgsRem(R, Cg.Cg.eres.args(r)):
  match r:
    case Cg.Cg.ERes.args{_}: h
    case Cg.Cg.ERes.one{_}: Unit{}

def u.rem.pick(+R: Nat, b: Bool, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, h1: u.RemLe(R, s1), h2: u.RemLe(R, s2)) ->
  u.RemLe(R, Bool.pick(Cr.Cir.Stmt, b, s1, s2)):
  match b:
    case True{}: h1
    case False{}: h2

def u.rem.maybe_if(+R: Nat, b: Bool, f: Unit -> Maybe<&2, Cg.Cg.Out>, g: Unit -> Maybe<&2, Cg.Cg.Out>,
  hf: u.MOutRem(R, f(Unit{})), hg: u.MOutRem(R, g(Unit{}))) ->
  u.MOutRem(R, Mc.Img.maybe_if(Cg.Cg.Out, b, f, g)):
  match b:
    case True{}: hf
    case False{}: hg

def u.rem.seq_if(+R: Nat, cf: Bool, +k: Nat, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, h1: u.RemLe(R, s1), h2: u.RemLe(R, s2)) ->
  u.RemLe(R, Cg.Cg.seq_if(cf, k, s1, s2)):
  match cf:
    case False{}: (h1, h2)
    case True{}: (h1, (h2, Unit{}))

def u.rem.bind_out(+R: Nat, m: Maybe<&2, Cg.Cg.Out>, f: Cg.Cg.Out -> Maybe<&2, Cg.Cg.Out>,
  hm: u.MOutRem(R, m), hf: @+o:Cg.Cg.Out -> u.OutRem(R, o) -> u.MOutRem(R, f(o))) ->
  u.MOutRem(R, Cg.Cg.bind_out(m, f)):
  match m:
    case None{}: Unit{}
    case Some{+o}: hf(o, hm)

def u.rem.bind_args(+R: Nat, m: Maybe<&2, Cg.Cg.ArgsOut>, f: Cg.Cg.ArgsOut -> Maybe<&2, Cg.Cg.Out>,
  hm: u.MArgsRem(R, m), hf: @+a:Cg.Cg.ArgsOut -> u.MArgsRem(R, Some{a}) -> u.MOutRem(R, f(a))) ->
  u.MOutRem(R, Cg.Cg.bind_args(m, f)):
  match m:
    case None{}: Unit{}
    case Some{+a}: hf(a, hm)

def u.rem.bind_stmt(+R: Nat, m: Maybe<&2, Cr.Cir.Stmt>, f: Cr.Cir.Stmt -> Maybe<&2, Cg.Cg.Out>,
  hm: u.MStmtRem(R, m), hf: @+s:Cr.Cir.Stmt -> u.RemLe(R, s) -> u.MOutRem(R, f(s))) ->
  u.MOutRem(R, Cg.Cg.bind_stmt(m, f)):
  match m:
    case None{}: Unit{}
    case Some{+s}: hf(s, hm)

def u.rem.finish_val(+R: Nat, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, o: Cg.Cg.Out, ho: u.OutRem(R, o)) ->
  u.MOutRem(R, Cg.Cg.finish_val(tail, k, owned, dst, o)):
  match tail o:
    case False{} Cg.Cg.Out{_, _, _, _, _, _, _}: ho
    case True{} Cg.Cg.Out{s, _, _, cf, _, _, _}: u.rem.seq_if(R, cf, k, s, Cg.Cg.ret_val(k, owned, dst), ho, u.rem.ret_val(R, k, owned, dst))

def u.rem.expr_fold(+R: Nat, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat, cell: Cr.Cir.Cell) ->
  u.MOutRem(R, Cg.Cg.expr_fold(tail, k, owned, dst, nr, cell)):
  match cell:
    case Cr.Cir.Cell{+f0, _, +f2, +f3}:
      +s = Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0), Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8), Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
            Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)))))
      +hs : u.RemLe(R, s) =
        u.rem.pick(R, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0), Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0), Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8), Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)))),
          Unit{},
          u.rem.pick(R, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0), Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8), Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))),
            Unit{},
            u.rem.pick(R, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8), Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3)), Unit{}, Unit{})))
      u.rem.finish_val(R, tail, k, owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}, hs)

def u.rem.ref_call.direct(+R: Nat, +h4R: N.Le(4n, R), tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +rat: U32,
  +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool) ->
  u.MOutRem(R, Cg.Cg.ref_call.direct(tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)):
  match tail:
    case True{}:
      +k = Cg.Cg.ctx.arity(ctx)
      +ta = Cg.Cg.r.ta(k)
      +arms : List<&2, Cr.Cir.Stmt> = [
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(k), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(1)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.res(k), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(3)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))]),
        Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.build_apps_regs(args, rs, dst),
          Mc.M.set(Cg.Cg.r.res(k), Mc.M.g(dst)), Mc.M.set(Cg.Cg.r.st(k), Mc.M.c(2)), Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0))])]
      +harms : u.RemLeList(R, arms) =
        ((Unit{}, (Unit{}, (Unit{}, Unit{}))),
         ((Unit{}, (Unit{}, (Unit{}, Unit{}))),
          ((Unit{}, (Unit{}, Unit{})),
           ((Unit{}, (u.rem.build_apps_regs(R, args, rs, dst), (Unit{}, (Unit{}, (Unit{}, Unit{}))))), Unit{}))))
      (u.rem.dec_list(R, owned),
        (u.rem.dec_params(R, k),
          (Unit{},
            (u.rem.switch(R, Mc.M.sub(Mc.M.g(ta), Mc.M.c(1)), arms, Mc.M.set(Cg.Cg.r.cont(k), Mc.M.c(0)), h4R, harms, Unit{}),
             Unit{}))))
    case False{}:
      +k = Cg.Cg.ctx.arity(ctx)
      (Unit{},
        ((Unit{}, (Unit{}, (u.rem.stuck(R, k, owned),
          ((Unit{}, (u.rem.bail(R, ctx, owned), Unit{})),
           (u.rem.dec_list(R, rs), (u.rem.bail(R, ctx, owned), Unit{})))))), Unit{}))

def u.rem.ref_call.fallback(+R: Nat, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +cat: U32,
  +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.ref_call.fallback(tail, k, owned, rat, cat, args, rs, dst, nr)):
  match tail:
    case True{}:
      u.rem.maybe_if(R, Cg.Cg.args_all_live(args) && U32.is_ne(rat, 0) &&
        Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n) && U32.is_eq(cat, 1),
        _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(k, owned, dst)]),
          Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{},
        (Unit{}, (u.rem.build_apps_regs(R, args, rs, dst), (u.rem.ret_eval(R, k, owned, dst), Unit{}))), Unit{})
    case False{}: Unit{}

def u.rem.ref_call.other(+R: Nat, +h4R: N.Le(4n, R), can_direct: Bool, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>,
  +rat: U32, +cat: U32, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat,
  +cid: U32, +cdp: U32, +cpure: Bool, +chnt: Bool) ->
  u.MOutRem(R, Cg.Cg.ref_call.other(can_direct, tail, ctx, owned, rat, cat, args, rs, dst, nr, cid, cdp, cpure, chnt)):
  match can_direct:
    case True{}: u.rem.ref_call.direct(R, h4R, tail, ctx, owned, rat, args, rs, dst, nr, cid, cdp, cpure, chnt)
    case False{}: u.rem.ref_call.fallback(R, tail, Cg.Cg.ctx.arity(ctx), owned, rat, cat, args, rs, dst, nr)

def u.rem.ref_call.prim.other(+R: Nat, +h4R: N.Le(4n, R), +rs_all: List<&2, Nat>, +tail: Bool, ctx: Cg.Cg.Ctx,
  +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +nargs: Nat, +aqm: U32, +args: List<&2, Cg.Cg.Arg>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.ref_call.prim(False{}, False{}, rs_all, tail, ctx, owned, hk, 0, nargs, aqm, args, dst, nr)):
  match ctx:
    case Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, +rc, meta, +consts, +cg}:
      +cinfo = Mc.Img.trie.find(cg, hk)
      +cid = Cg.Cg.info.id(cinfo)
      +car = Cg.Cg.info.arity(cinfo)
      +cqm = Cg.Cg.info.qmask(cinfo)
      +cdp = Cg.Cg.info.depth(cinfo)
      +cpure = Cg.Cg.info.pure(cinfo)
      +chnt = Cg.Cg.info.has_nt(cinfo)
      +rat = Mc.Img.trie.find(rc, hk)
      +cat = Mc.Img.trie.find(consts, hk)
      +can_direct = U32.is_ne(cid, 0) && Nat.is_eq(nargs, car) && U32.is_eq(aqm, cqm) &&
        U32.is_lt(cdp, 10) && U32.is_ne(rat, 0) && tail
      u.rem.ref_call.other(R, h4R, can_direct, tail, Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg},
        owned, rat, cat, args, rs_all, dst, nr, cid, cdp, cpure, chnt)

def u.rem.ref_call.prim(+R: Nat, +h4R: N.Le(4n, R), is_p1: Bool, is_p2: Bool, rs: List<&2, Nat>, +tail: Bool, ctx: Cg.Cg.Ctx,
  +owned: List<&2, Nat>, +hk: List<&2, Word(8n)>, +pid: U32, +nargs: Nat, +aqm: U32, +args: List<&2, Cg.Cg.Arg>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.ref_call.prim(is_p1, is_p2, rs, tail, ctx, owned, hk, pid, nargs, aqm, args, dst, nr)):
  match is_p1 is_p2 rs ctx:
    case True{} _ Con{+r0, _} Cg.Cg.Ctx{+sk, +at, +sm, +k, +sqm, +ids, +refs, +rc, +meta, +consts, +cg}:
      +ctx1 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}
      u.rem.bind_stmt(R, Cg.Cg.emit_prim1(ctx1, owned, pid, r0, dst),
        s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx1), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}),
        u.rem.emit_prim1(R, ctx1, owned, pid, r0, dst),
        +s => hs => u.rem.finish_val(R, tail, Cg.Cg.ctx.arity(ctx1), owned, dst,
          Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}, hs))
    case False{} True{} Con{+r0, Con{+r1, _}} Cg.Cg.Ctx{+sk, +at, +sm, +k, +sqm, +ids, +refs, +rc, +meta, +consts, +cg}:
      +ctx1 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}
      u.rem.bind_stmt(R, Cg.Cg.emit_prim2(ctx1, owned, pid, r0, r1, dst),
        s => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx1), owned, dst, Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}),
        u.rem.emit_prim2(R, ctx1, owned, pid, r0, r1, dst),
        +s => hs => u.rem.finish_val(R, tail, Cg.Cg.ctx.arity(ctx1), owned, dst,
          Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, True{}, False{}, False{}, False{}}, hs))
    case True{} True{} Nil{} Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}:
      u.rem.ref_call.prim.other(R, h4R, Nil{}, tail, Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}, owned, hk, nargs, aqm, args, dst, nr)
    case True{} False{} Nil{} Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}:
      u.rem.ref_call.prim.other(R, h4R, Nil{}, tail, Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}, owned, hk, nargs, aqm, args, dst, nr)
    case False{} True{} Nil{} Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}:
      u.rem.ref_call.prim.other(R, h4R, Nil{}, tail, Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}, owned, hk, nargs, aqm, args, dst, nr)
    case False{} True{} Con{r0, Nil{}} Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}:
      u.rem.ref_call.prim.other(R, h4R, Con{r0, Nil{}}, tail, Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}, owned, hk, nargs, aqm, args, dst, nr)
    case False{} False{} rs_all Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}:
      u.rem.ref_call.prim.other(R, h4R, rs_all, tail, Cg.Cg.Ctx{sk, at, sm, k, sqm, ids, refs, rc, meta, consts, cg}, owned, hk, nargs, aqm, args, dst, nr)

def u.rem.ref_call.self(+R: Nat, +h4R: N.Le(4n, R), is_self: Bool, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>,
  +hk: List<&2, Word(8n)>, +nargs: Nat, +aqm: U32, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.ref_call.self(is_self, tail, ctx, owned, hk, nargs, aqm, args, rs, dst, nr)):
  match is_self:
    case True{}:
      +k = Cg.Cg.ctx.arity(ctx)
      (u.rem.dec_list(R, owned), (u.rem.dec_params(R, k), (u.rem.assign_params(R, rs, 0n), (Unit{}, (Unit{}, Unit{})))))
    case False{}:
      +mval = Mc.Img.trie.find(Cg.Cg.ctx.meta(ctx), hk)
      +pid = U32.and(mval, 255)
      +is_p1 = U32.is_ne(pid, 0) && U32.is_le(pid, 11) && Nat.is_eq(nargs, 1n) && U32.is_eq(aqm, 1)
      +is_p2 = U32.is_ge(pid, 12) && Nat.is_eq(nargs, 2n) && U32.is_eq(aqm, 3)
      u.rem.ref_call.prim(R, h4R, is_p1, is_p2, rs, tail, ctx, owned, hk, pid, nargs, aqm, args, dst, nr)

def u.rem.expr.ref_call(+R: Nat, +h4R: N.Le(4n, R), +tail: Bool, ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>,
  +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +rs: List<&2, Nat>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr)):
  match ctx:
    case Cg.Cg.Ctx{+sk, at, sm, +k, +sqmask, ids, refs, +rc, meta, consts, cg}:
      +nargs = List.length(&2, Cg.Cg.Arg, args)
      +aqm = Cg.Cg.args_qmask(args, 0n, 0)
      +is_self = tail && Sd.Name.is_eq(hk, sk) && Nat.is_eq(nargs, k) && U32.is_eq(aqm, sqmask) &&
        U32.is_ne(Mc.Img.trie.find(rc, sk), 0)
      u.rem.ref_call.self(R, h4R, is_self, tail, Cg.Cg.Ctx{sk, at, sm, k, sqmask, ids, refs, rc, meta, consts, cg},
        owned, hk, nargs, aqm, args, rs, dst, nr)

def u.rem.expr.var(+R: Nat, m: Maybe<&2, Nat>, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.expr.var(m, tail, k, owned, dst, nr)):
  match m:
    case None{}: Unit{}
    case Some{+r}:
      u.rem.finish_val(R, tail, k, owned, dst,
        Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.g(r)), Mc.M.inc(dst)]), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}},
        (Unit{}, (((Unit{}, Unit{}), Unit{}), Unit{})))

def u.rem.expr.ref.tail(+R: Nat, tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rat: U32, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.expr.ref.tail(tail, k, owned, rat, dst, nr)):
  match tail:
    case True{}:
      u.rem.maybe_if(R, U32.is_ne(rat, 0),
        _ => Some{Cg.Cg.Out{Mc.M.do([Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.ret_eval(k, owned, dst)]),
          Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, True{}, False{}, False{}}},
        _ => None{}, (Unit{}, (u.rem.ret_eval(R, k, owned, dst), Unit{})), Unit{})
    case False{}: Unit{}

def u.rem.expr.ref.const(+R: Nat, is_c: Bool, is_t: Bool, +cat: U32, +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>,
  +rk: List<&2, Word(8n)>, +dst: Nat, +nr: Nat) ->
  u.MOutRem(R, Cg.Cg.expr.ref.const(is_c, is_t, cat, tail, ctx, owned, rk, dst, nr)):
  match is_c is_t:
    case True{} _:
      u.rem.finish_val(R, tail, Cg.Cg.ctx.arity(ctx), owned, dst,
        Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(cat)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}, Unit{})
    case False{} True{}:
      +rat = Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk)
      u.rem.maybe_if(R, U32.is_ne(rat, 0),
        _ => Cg.Cg.finish_val(tail, Cg.Cg.ctx.arity(ctx), owned, dst,
          Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
        _ => None{},
        u.rem.finish_val(R, tail, Cg.Cg.ctx.arity(ctx), owned, dst,
          Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(rat)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}, Unit{}), Unit{})
    case False{} False{}:
      u.rem.expr.ref.tail(R, tail, Cg.Cg.ctx.arity(ctx), owned, Mc.Img.trie.find(Cg.Cg.ctx.ref_cells(ctx), rk), dst, nr)

def u.rem.out.join_let(+R: Nat, +tail: Bool, +k: Nat, +q: Bk.Quan, +rv: Nat, +owned: List<&2, Nat>,
  ov: Cg.Cg.Out, ob: Cg.Cg.Out, hv: u.OutRem(R, ov), hb: u.OutRem(R, ob)) ->
  u.MOutRem(R, Cg.Cg.out.join_let(tail, k, q, rv, owned, ov, ob)):
  match ov ob:
    case Cg.Cg.Out{+sv, +mrv, +dpv, +cfv, _, _, +hntv} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, +ueb, +ulb, +hntb}:
      +need_d = U32.is_eq(Mc.Img.quan(q), 2)
      +chk = Bool.pick(Cr.Cir.Stmt, need_d, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), Cg.Cg.stuck(k, Con{rv, owned})), Mc.M.nop())
      +hchk : u.RemLe(R, chk) = u.rem.pick(R, need_d,
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(rv), Mc.F.data())), Cg.Cg.stuck(k, Con{rv, owned})), Mc.M.nop(),
        (u.rem.stuck(R, k, Con{rv, owned}), Unit{}), Unit{})
      +cf1 = cfv || need_d
      +s1 = Cg.Cg.seq_if(cfv, k, sv, chk)
      +hs1 = u.rem.seq_if(R, cfv, k, sv, chk, hv, hchk)
      +s2 = Cg.Cg.seq_if(cf1, k, s1, sb)
      +hs2 = u.rem.seq_if(R, cf1, k, s1, sb, hs1, hb)
      +s3 = Bool.pick(Cr.Cir.Stmt, tail, s2, Cg.Cg.seq_if(cf1 || cfb, k, s2, Mc.M.dec(rv)))
      +hs3 = u.rem.pick(R, tail, s2, Cg.Cg.seq_if(cf1 || cfb, k, s2, Mc.M.dec(rv)), hs2,
        u.rem.seq_if(R, cf1 || cfb, k, s2, Mc.M.dec(rv), hs2, Unit{}))
      u.rem.maybe_if(R, Bool.not(hntv),
        _ => Some{Cg.Cg.Out{s3, Cg.Cg.nat_max(mrv, mrb), U32.max(dpv, dpb), cf1 || cfb, ueb, ulb, hntb}},
        _ => None{}, hs3, Unit{})

def u.rem.out.join_con(+R: Nat, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +rt: Nat, +dst: Nat,
  oh: Cg.Cg.Out, ot: Cg.Cg.Out, hh: u.OutRem(R, oh), ht: u.OutRem(R, ot)) ->
  u.MOutRem(R, Cg.Cg.out.join_con(tail, k, owned, rh, rt, dst, oh, ot)):
  match oh ot:
    case Cg.Cg.Out{+sh, +mrh, +dph, +cfh, _, _, +hnth} Cg.Cg.Out{+st, +mrt, +dpt, +cft, _, _, +hntt}:
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(rh), Mc.M.g(rt), Mc.M.c(1))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(rh)), Mc.M.fv(Mc.M.g(rt))), Mc.M.c(13))), Mc.M.g(rh), Mc.M.g(rt))
      +s1 = Cg.Cg.seq_if(cfh, k, sh, st)
      +hs1 = u.rem.seq_if(R, cfh, k, sh, st, hh, ht)
      +s2 = Cg.Cg.seq_if(cfh || cft, k, s1, mk)
      +hs2 = u.rem.seq_if(R, cfh || cft, k, s1, mk, hs1, Unit{})
      u.rem.finish_val(R, tail, k, owned, dst,
        Cg.Cg.Out{s2, Cg.Cg.nat_max(Cg.Cg.nat_max(mrh, mrt), 1n+dst), U32.max(dph, dpt), cfh || cft, False{}, False{}, hnth || hntt}, hs2)

def u.rem.out.join_succ(+R: Nat, +tail: Bool, +k: Nat, +owned: List<&2, Nat>, +rn: Nat, +dst: Nat,
  on: Cg.Cg.Out, hn: u.OutRem(R, on)) ->
  u.MOutRem(R, Cg.Cg.out.join_succ(tail, k, owned, rn, dst, on)):
  match on:
    case Cg.Cg.Out{+ss, +mrn, +dpn, +cfn, _, _, +hntn}:
      +ta = Cg.Cg.r.ta(k)
      +mk = Mc.M.if(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(rn)), Mc.M.c(Mc.T.nat())),
        Mc.M.lt(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(4294967295))),
        Mc.M.do([Mc.M.make(dst, Mc.M.c(Mc.M.h.nat()), Mc.M.add(Mc.M.f(2n, Mc.M.g(rn)), Mc.M.c(1)), Mc.M.c(0)), Mc.M.dec(rn)]),
        Mc.M.do([
          Mc.M.make(ta, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(rn)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(rn)), Mc.M.c(13))), Mc.M.g(rn), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
          Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
            Mc.M.and(Mc.M.f(0n, Mc.M.g(ta)), Mc.M.c(Mc.F.data()))),
            Mc.M.shl(Mc.M.fv(Mc.M.g(ta)), Mc.M.c(13))), Mc.M.c(Mc.I.lab(Mc.N.succ())), Mc.M.g(ta))]))
      +hmk : u.RemLe(R, mk) = ((Unit{}, (Unit{}, Unit{})), (Unit{}, (Unit{}, Unit{})))
      u.rem.finish_val(R, tail, k, owned, dst,
        Cg.Cg.Out{Cg.Cg.seq_if(cfn, k, ss, mk), Cg.Cg.nat_max(mrn, 1n+dst), dpn, cfn, False{}, False{}, hntn},
        u.rem.seq_if(R, cfn, k, ss, mk, hn, hmk))

def u.rem.out.join_tup(+R: Nat, +tail: Bool, +k: Nat, +qv: U32, +owned: List<&2, Nat>, +ra: Nat, +rb: Nat, +dst: Nat,
  oa: Cg.Cg.Out, ob: Cg.Cg.Out, ha: u.OutRem(R, oa), hb: u.OutRem(R, ob)) ->
  u.MOutRem(R, Cg.Cg.out.join_tup(tail, k, qv, owned, ra, rb, dst, oa, ob)):
  match oa ob:
    case Cg.Cg.Out{+sa, +mra, +dpa, +cfa, _, _, +hnta} Cg.Cg.Out{+sb, +mrb, +dpb, +cfb, _, _, +hntb}:
      +mk = Mc.M.make(dst, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(qv), Mc.M.c(Mc.F.value())),
        Mc.M.data.of(Mc.M.g(ra), Mc.M.g(rb), Mc.M.c(qv))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(ra)), Mc.M.fv(Mc.M.g(rb))), Mc.M.c(13))), Mc.M.g(ra), Mc.M.g(rb))
      +s1 = Cg.Cg.seq_if(cfa, k, sa, sb)
      +hs1 = u.rem.seq_if(R, cfa, k, sa, sb, ha, hb)
      +s2 = Cg.Cg.seq_if(cfa || cfb, k, s1, mk)
      +hs2 = u.rem.seq_if(R, cfa || cfb, k, s1, mk, hs1, Unit{})
      u.rem.finish_val(R, tail, k, owned, dst,
        Cg.Cg.Out{s2, Cg.Cg.nat_max(Cg.Cg.nat_max(mra, mrb), 1n+dst), U32.max(dpa, dpb), cfa || cfb, False{}, False{}, hnta || hntb}, hs2)

def u.rem.args_out.cons(+R: Nat, +k: Nat, +r: Nat, o1: Cg.Cg.Out, m2: Maybe<&2, Cg.Cg.ArgsOut>,
  h1: u.OutRem(R, o1), h2: u.MArgsRem(R, m2)) ->
  u.MArgsRem(R, Cg.Cg.args_out.cons(k, r, o1, m2)):
  match o1 m2:
    case Cg.Cg.Out{s1, _, _, cf1, _, _, _} Some{Cg.Cg.ArgsOut{s2, _, _, _, _, _, _}}:
      u.rem.seq_if(R, cf1, k, s1, s2, h1, h2)
    case Cg.Cg.Out{_, _, _, _, _, _, _} None{}: Unit{}

def u.rem.args_out.then(+R: Nat, +k: Nat, ao: Cg.Cg.ArgsOut, mo: Maybe<&2, Cg.Cg.Out>,
  ha: u.MArgsRem(R, Some{ao}), hb: u.MOutRem(R, mo)) ->
  u.MOutRem(R, Cg.Cg.args_out.then(k, ao, mo)):
  match ao mo:
    case Cg.Cg.ArgsOut{sa, _, _, _, _, cfa, _} Some{Cg.Cg.Out{sb, _, _, _, _, _, _}}:
      u.rem.seq_if(R, cfa, k, sa, sb, ha, hb)
    case Cg.Cg.ArgsOut{_, _, _, _, _, _, _} None{}: Unit{}

def u.rem.out.seq_pair(+R: Nat, +k: Nat, oh: Cg.Cg.Out, oa: Cg.Cg.Out, hh: u.OutRem(R, oh), ha: u.OutRem(R, oa)) ->
  u.MOutRem(R, Cg.Cg.out.seq_pair(k, oh, oa)):
  match oh oa:
    case Cg.Cg.Out{sh, _, _, cfh, _, _, _} Cg.Cg.Out{sa, _, _, _, _, _, _}:
      u.rem.seq_if(R, cfh, k, sh, sa, hh, ha)

def u.rem.out.seq_bounded(+R: Nat, +k: Nat, oa: Cg.Cg.Out, ob: Cg.Cg.Out, ha: u.OutRem(R, oa), hb: u.OutRem(R, ob)) ->
  u.MOutRem(R, Cg.Cg.out.seq_bounded(k, oa, ob)):
  match oa ob:
    case Cg.Cg.Out{+sa, mra, dpa, +cfa, _, _, hnta} Cg.Cg.Out{+sb, mrb, dpb, cfb, ueb, ulb, hntb}:
      u.rem.maybe_if(R, Bool.not(hnta),
        _ => Some{Cg.Cg.Out{Cg.Cg.seq_if(cfa, k, sa, sb), Cg.Cg.nat_max(mra, mrb), U32.max(dpa, dpb), cfa || cfb, ueb, ulb, hntb}},
        _ => None{}, u.rem.seq_if(R, cfa, k, sa, sb, ha, hb), Unit{})

def u.rem.ebr.live(+R: Nat, live: Bool, f: Unit -> Maybe<&2, Cg.Cg.Out>, hf: u.MOutRem(R, f(Unit{}))) ->
  u.MOutRem(R, Cg.Cg.ebr.live(live, f)):
  match live:
    case True{}: hf
    case False{}: Unit{}

def u.rem.ebr.maybe(-A: Data, +R: Nat, m: Maybe<&2, A>, f: A -> Maybe<&2, Cg.Cg.Out>, g: Unit -> Maybe<&2, Cg.Cg.Out>,
  hf: @+x:A -> u.MOutRem(R, f(x)), hg: u.MOutRem(R, g(Unit{}))) ->
  u.MOutRem(R, Cg.Cg.ebr.maybe(A, m, f, g)):
  match m:
    case Some{+x}: hf(x)
    case None{}: hg

def u.rem.ebr.spine(+R: Nat, sp: Cg.Cg.Spine, tail: Bool,
  on_ref: List<&2, Word(8n)> -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  on_gen: Bk.Term -> List<&2, Cg.Cg.Arg> -> Maybe<&2, Cg.Cg.Out>,
  href: @+hk:List<&2, Word(8n)> -> @+args:List<&2, Cg.Cg.Arg> -> u.MOutRem(R, on_ref(hk, args)),
  hgen: @+hd:Bk.Term -> @+args:List<&2, Cg.Cg.Arg> -> u.MOutRem(R, on_gen(hd, args))) ->
  u.MOutRem(R, Cg.Cg.ebr.spine(sp, tail, on_ref, on_gen)):
  match sp:
    case Cg.Cg.Spine{head, +args}:
      match head tail:
        case Bk.Term.Ref{+hk} True{}: href(hk, args)
        case Bk.Term.Ref{+hk} False{}: href(hk, args)
        case Bk.Term.Var{a} True{}: hgen(Bk.Term.Var{a}, args)
        case Bk.Term.Ann{a, b} True{}: hgen(Bk.Term.Ann{a, b}, args)
        case Bk.Term.Let{a, b, c} True{}: hgen(Bk.Term.Let{a, b, c}, args)
        case Bk.Term.Typ{a} True{}: hgen(Bk.Term.Typ{a}, args)
        case Bk.Term.Min{a, b} True{}: hgen(Bk.Term.Min{a, b}, args)
        case Bk.Term.All{a, b, c} True{}: hgen(Bk.Term.All{a, b, c}, args)
        case Bk.Term.Lam{a, b} True{}: hgen(Bk.Term.Lam{a, b}, args)
        case Bk.Term.App{a, b, c} True{}: hgen(Bk.Term.App{a, b, c}, args)
        case Bk.Term.Sig{a, b, c} True{}: hgen(Bk.Term.Sig{a, b, c}, args)
        case Bk.Term.Tup{a, b, c} True{}: hgen(Bk.Term.Tup{a, b, c}, args)
        case Bk.Term.Prj{a} True{}: hgen(Bk.Term.Prj{a}, args)
        case Bk.Term.Enu{a} True{}: hgen(Bk.Term.Enu{a}, args)
        case Bk.Term.Lab{a} True{}: hgen(Bk.Term.Lab{a}, args)
        case Bk.Term.Mat{a, b, c} True{}: hgen(Bk.Term.Mat{a, b, c}, args)
        case Bk.Term.Efq{} True{}: hgen(Bk.Term.Efq{}, args)
        case Bk.Term.Eql{a, b, c} True{}: hgen(Bk.Term.Eql{a, b, c}, args)
        case Bk.Term.Rfl{} True{}: hgen(Bk.Term.Rfl{}, args)
        case Bk.Term.Rwt{a, b, c} True{}: hgen(Bk.Term.Rwt{a, b, c}, args)
        case Bk.Term.Var{_} False{}: Unit{}
        case Bk.Term.Ann{_, _} False{}: Unit{}
        case Bk.Term.Let{_, _, _} False{}: Unit{}
        case Bk.Term.Typ{_} False{}: Unit{}
        case Bk.Term.Min{_, _} False{}: Unit{}
        case Bk.Term.All{_, _, _} False{}: Unit{}
        case Bk.Term.Lam{_, _} False{}: Unit{}
        case Bk.Term.App{_, _, _} False{}: Unit{}
        case Bk.Term.Sig{_, _, _} False{}: Unit{}
        case Bk.Term.Tup{_, _, _} False{}: Unit{}
        case Bk.Term.Prj{_} False{}: Unit{}
        case Bk.Term.Enu{_} False{}: Unit{}
        case Bk.Term.Lab{_} False{}: Unit{}
        case Bk.Term.Mat{_, _, _} False{}: Unit{}
        case Bk.Term.Efq{} False{}: Unit{}
        case Bk.Term.Eql{_, _, _} False{}: Unit{}
        case Bk.Term.Rfl{} False{}: Unit{}
        case Bk.Term.Rwt{_, _, _} False{}: Unit{}

def u.rem.ebr.args_one(+R: Nat, m1: Maybe<&2, Cg.Cg.Out>, f: Cg.Cg.Out -> Maybe<&2, Cg.Cg.ArgsOut>,
  h1: u.MOutRem(R, m1), hf: @+o:Cg.Cg.Out -> u.OutRem(R, o) -> u.MArgsRem(R, f(o))) ->
  u.MArgsRem(R, Cg.Cg.ebr.args_one(m1, f)):
  match m1:
    case None{}: Unit{}
    case Some{+o}: hf(o, h1)

def u.rem.ebr.ref_args(+R: Nat, +h4R: N.Le(4n, R), +tail: Bool, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>,
  +hk: List<&2, Word(8n)>, +args: List<&2, Cg.Cg.Arg>, +dst: Nat, ao: Cg.Cg.ArgsOut, ha: u.MArgsRem(R, Some{ao})) ->
  u.MOutRem(R, Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)):
  match ao:
    case Cg.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      u.rem.args_out.then(R, Cg.Cg.ctx.arity(ctx), Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
        Cg.Cg.expr.ref_call(tail, ctx, owned, hk, args, rs, dst, nr2), ha,
        u.rem.expr.ref_call(R, h4R, tail, ctx, owned, hk, args, rs, dst, nr2))

def u.rem.ebr.gen_args(+R: Nat, +k: Nat, +owned: List<&2, Nat>, +rh: Nat, +args: List<&2, Cg.Cg.Arg>, +dst: Nat,
  ao: Cg.Cg.ArgsOut, ha: u.MArgsRem(R, Some{ao})) ->
  u.MOutRem(R, Cg.Cg.ebr.gen_args(k, owned, rh, args, dst, ao)):
  match ao:
    case Cg.Cg.ArgsOut{+sa, +rs, +nr2, +mra, +dpa, +cfa, +hnta}:
      +s = Mc.M.do([Mc.M.set(dst, Mc.M.g(rh)), Cg.Cg.build_apps_regs(args, rs, dst), Cg.Cg.ret_eval(k, owned, dst)])
      +hs : u.RemLe(R, s) = (Unit{}, (u.rem.build_apps_regs(R, args, rs, dst), (u.rem.ret_eval(R, k, owned, dst), Unit{})))
      u.rem.maybe_if(R, Cg.Cg.args_all_live(args) && Nat.is_eq(List.length(&2, Cg.Cg.Arg, args), 1n),
        _ => Cg.Cg.args_out.then(k, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
          Some{Cg.Cg.Out{s, Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}),
        _ => None{},
        u.rem.args_out.then(R, k, Cg.Cg.ArgsOut{sa, rs, nr2, mra, dpa, cfa, hnta},
          Some{Cg.Cg.Out{s, Cg.Cg.nat_max(nr2, 1n+dst), 0, False{}, True{}, False{}, False{}}}, ha, hs), Unit{})

def u.rem.tbr.con_parts(+R: Nat, cp: Cg.Cg.ConParts, f: Bk.Term -> Bk.Term -> Maybe<&2, Cg.Cg.Out>,
  hf: @+h:Bk.Term -> @+t:Bk.Term -> u.MOutRem(R, f(h, t))) ->
  u.MOutRem(R, Cg.Cg.tbr.con_parts(cp, f)):
  match cp:
    case Cg.Cg.ConParts{+h, +t}: hf(h, t)

def u.rem.expr.q0_arg(+R: Nat, t: Bk.Term, +k: Nat, +env: List<&2, Nat>, +owned: List<&2, Nat>, +r: Nat, +nr1: Nat) ->
  u.MOutRem(R, Cg.Cg.expr.q0_arg(t, k, env, owned, r, nr1)):
  match t:
    case Bk.Term.Var{i}: u.rem.expr.var(R, Cg.Cg.env.get(env, i), False{}, k, owned, r, nr1)
    case Bk.Term.Ref{_}: Unit{}
    case Bk.Term.Ann{_, _}: Unit{}
    case Bk.Term.Let{_, _, _}: Unit{}
    case Bk.Term.Typ{_}: Unit{}
    case Bk.Term.Min{_, _}: Unit{}
    case Bk.Term.All{_, _, _}: Unit{}
    case Bk.Term.Lam{_, _}: Unit{}
    case Bk.Term.App{_, _, _}: Unit{}
    case Bk.Term.Sig{_, _, _}: Unit{}
    case Bk.Term.Tup{_, _, _}: Unit{}
    case Bk.Term.Prj{_}: Unit{}
    case Bk.Term.Enu{_}: Unit{}
    case Bk.Term.Lab{_}: Unit{}
    case Bk.Term.Mat{_, _, _}: Unit{}
    case Bk.Term.Efq{}: Unit{}
    case Bk.Term.Eql{_, _, _}: Unit{}
    case Bk.Term.Rfl{}: Unit{}
    case Bk.Term.Rwt{_, _, _}: Unit{}

def u.rem.expr(+R: Nat, +h4R: N.Le(4n, R), fuel: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>, +owned: List<&2, Nat>,
  +nr: Nat, task: Cg.Cg.ETask) -> u.EResRem(R, Cg.Cg.expr(fuel, ctx, env, owned, nr, task)):
  match fuel task:
    case 0n Cg.Cg.ETask.expr{_, _, _}: Unit{}
    case 0n Cg.Cg.ETask.args{_}: Unit{}
    case 1n+_ Cg.Cg.ETask.args{Nil{}}: Unit{}
    case 1n+(+f) Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q0{}, +t}, +rest}}:
      u.rem.ebr.args_one(R, Cg.Cg.expr.q0_arg(t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr),
        o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
          Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))),
        u.rem.expr.q0_arg(R, t, Cg.Cg.ctx.arity(ctx), env, owned, nr, 1n+nr),
        +o1 => h1 => u.rem.args_out.cons(R, Cg.Cg.ctx.arity(ctx), nr, o1,
          Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})), h1,
          u.eres.args.rem(R, Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}),
            u.rem.expr(R, h4R, f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))
    case 1n+(+f) Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q1{}, +t}, +rest}}:
      u.rem.ebr.args_one(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
        o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
          Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))),
        u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr}),
          u.rem.expr(R, h4R, f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
        +o1 => h1 => u.rem.args_out.cons(R, Cg.Cg.ctx.arity(ctx), nr, o1,
          Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})), h1,
          u.eres.args.rem(R, Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}),
            u.rem.expr(R, h4R, f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))
    case 1n+(+f) Cg.Cg.ETask.args{Con{Cg.Cg.Arg{Bk.Quan.Q2{}, +t}, +rest}}:
      u.rem.ebr.args_one(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
        o1 => Cg.Cg.args_out.cons(Cg.Cg.ctx.arity(ctx), nr, o1,
          Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))),
        u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr}),
          u.rem.expr(R, h4R, f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, t, nr})),
        +o1 => h1 => u.rem.args_out.cons(R, Cg.Cg.ctx.arity(ctx), nr, o1,
          Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest})), h1,
          u.eres.args.rem(R, Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}),
            u.rem.expr(R, h4R, f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{rest}))))
    case 1n+_ Cg.Cg.ETask.expr{+tail, Bk.Term.Var{i}, +dst}:
      u.rem.expr.var(R, Cg.Cg.env.get(env, i), tail, Cg.Cg.ctx.arity(ctx), owned, dst, nr)
    case 1n+_ Cg.Cg.ETask.expr{+tail, Bk.Term.Lab{+lk}, +dst}:
      +lid = Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)
      +s = Bool.pick(Cr.Cir.Stmt, U32.is_le(lid, 16), Mc.M.set(dst, Mc.M.c(Mc.I.lab(lid))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0)))
      u.rem.finish_val(R, tail, Cg.Cg.ctx.arity(ctx), owned, dst,
        Cg.Cg.Out{s, Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}},
        u.rem.pick(R, U32.is_le(lid, 16), Mc.M.set(dst, Mc.M.c(Mc.I.lab(lid))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(lid), Mc.M.c(0)), Unit{}, Unit{}))
    case 1n+_ Cg.Cg.ETask.expr{+tail, Bk.Term.Ref{+rk}, +dst}:
      +cat = Mc.Img.trie.find(Cg.Cg.ctx.consts(ctx), rk)
      u.rem.expr.ref.const(R, U32.is_ge(cat, 2), U32.is_eq(cat, 1), cat, tail, ctx, owned, rk, dst, nr)
    case 1n+_ Cg.Cg.ETask.expr{+tail, Bk.Term.Rfl{}, +dst}:
      u.rem.finish_val(R, tail, Cg.Cg.ctx.arity(ctx), owned, dst,
        Cg.Cg.Out{Mc.M.make(dst, Mc.M.c(U32.or(Mc.T.rfl(), Mc.F.data())), Mc.M.c(0), Mc.M.c(0)),
          Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}, Unit{})
    case 1n+(+f) Cg.Cg.ETask.expr{+tail, Bk.Term.Ann{x, _}, +dst}:
      u.rem.expr(R, h4R, f, ctx, env, owned, nr, Cg.Cg.ETask.expr{tail, x, dst})
    case 1n+(+f) Cg.Cg.ETask.expr{+tail, Bk.Term.Let{+q, +v, +body}, +dst}:
      u.rem.ebr.live(R, El.Quan.live(q), _ =>
        Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov =>
          Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})), ob =>
            Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob))),
        u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
          ov => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})),
            ob => Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob)),
          u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}),
            u.rem.expr(R, h4R, f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
          +ov => hv => u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})),
            ob => Cg.Cg.out.join_let(tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob),
            u.eres.out.rem(R, Cg.Cg.expr(f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst}),
              u.rem.expr(R, h4R, f, ctx, Con{nr, env}, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.expr{tail, body, dst})),
            +ob => hb => u.rem.out.join_let(R, tail, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob, hv, hb))))
    case 1n+(+f) Cg.Cg.ETask.expr{+tail, Bk.Term.Tup{+q, +a, +b}, +dst}:
      +k = Cg.Cg.ctx.arity(ctx)
      +e : Bk.Term = Bk.Term.Tup{q, a, b}
      u.rem.ebr.maybe(Cr.Cir.Cell, R, Mc.Img.fold(e),
        cell => Cg.Cg.expr_fold(tail, k, owned, dst, nr, cell),
        _ => Cg.Cg.ebr.maybe(U32, Cg.Cg.static_singleton(e),
          sc => Cg.Cg.finish_val(tail, k, owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
          _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(e),
            cp => Cg.Cg.tbr.con_parts(cp, ch => ct =>
              Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
                  Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)))),
            _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(e),
              sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                Cg.Cg.out.join_succ(tail, k, owned, nr, dst, on)),
              _ => Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))))),
        +cell => u.rem.expr_fold(R, tail, k, owned, dst, nr, cell),
        u.rem.ebr.maybe(U32, R, Cg.Cg.static_singleton(e),
          sc => Cg.Cg.finish_val(tail, k, owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}),
          _ => Cg.Cg.ebr.maybe(Cg.Cg.ConParts, Cg.Cg.as_con(e),
            cp => Cg.Cg.tbr.con_parts(cp, ch => ct =>
              Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
                  Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)))),
            _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(e),
              sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                Cg.Cg.out.join_succ(tail, k, owned, nr, dst, on)),
              _ => Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))))),
          +sc => u.rem.finish_val(R, tail, k, owned, dst, Cg.Cg.Out{Mc.M.set(dst, Mc.M.c(sc)), Cg.Cg.nat_max(nr, 1n+dst), 0, False{}, False{}, False{}, False{}}, Unit{}),
          u.rem.ebr.maybe(Cg.Cg.ConParts, R, Cg.Cg.as_con(e),
            cp => Cg.Cg.tbr.con_parts(cp, ch => ct =>
              Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
                  Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)))),
            _ => Cg.Cg.ebr.maybe(Bk.Term, Cg.Cg.as_succ(e),
              sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                Cg.Cg.out.join_succ(tail, k, owned, nr, dst, on)),
              _ => Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))))),
            +cp => u.rem.tbr.con_parts(R, cp, ch => ct =>
              Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})), oh =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})), ot =>
                  Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot))),
              +ch => +ct => u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})),
                oh => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})),
                  ot => Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot)),
                u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr}),
                  u.rem.expr(R, h4R, f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, ch, nr})),
                +oh => hh => u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})),
                  ot => Cg.Cg.out.join_con(tail, k, owned, nr, 1n+nr, dst, oh, ot),
                  u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr}),
                    u.rem.expr(R, h4R, f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, ct, 1n+nr})),
                  +ot => ht => u.rem.out.join_con(R, tail, k, owned, nr, 1n+nr, dst, oh, ot, hh, ht)))),
            u.rem.ebr.maybe(Bk.Term, R, Cg.Cg.as_succ(e),
              sn => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})), on =>
                Cg.Cg.out.join_succ(tail, k, owned, nr, dst, on)),
              _ => Cg.Cg.ebr.live(El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)))),
              +sn => u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})),
                on => Cg.Cg.out.join_succ(tail, k, owned, nr, dst, on),
                u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr}),
                  u.rem.expr(R, h4R, f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, sn, nr})),
                +on => hn => u.rem.out.join_succ(R, tail, k, owned, nr, dst, on, hn)),
              u.rem.ebr.live(R, El.Quan.live(q), _ =>
                Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})), oa =>
                  Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})), ob =>
                    Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob))),
                u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})),
                  oa => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})),
                    ob => Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob)),
                  u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr}),
                    u.rem.expr(R, h4R, f, ctx, env, owned, 2n+nr, Cg.Cg.ETask.expr{False{}, a, nr})),
                  +oa => ha => u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})),
                    ob => Cg.Cg.out.join_tup(tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob),
                    u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr}),
                      u.rem.expr(R, h4R, f, ctx, env, Con{nr, owned}, 2n+nr, Cg.Cg.ETask.expr{False{}, b, 1n+nr})),
                    +ob => hb => u.rem.out.join_tup(R, tail, k, Mc.Img.quan(q), owned, nr, 1n+nr, dst, oa, ob, ha, hb))))))))
    case 1n+(+f) Cg.Cg.ETask.expr{+tail, Bk.Term.App{+aq, +af, +ax}, +dst}:
      +k = Cg.Cg.ctx.arity(ctx)
      u.rem.ebr.spine(R, Cg.Cg.spine(Bk.Term.App{aq, af, ax}), tail,
        hk => +args => Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})),
          ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao)),
        head => +args => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})), oh =>
          Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
            ao => Cg.Cg.ebr.gen_args(k, owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(k, oh, oa))),
        +hk => +args => u.rem.bind_args(R, Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})),
          ao => Cg.Cg.ebr.ref_args(tail, ctx, owned, hk, args, dst, ao),
          u.eres.args.rem(R, Cg.Cg.expr(f, ctx, env, owned, nr, Cg.Cg.ETask.args{args}),
            u.rem.expr(R, h4R, f, ctx, env, owned, nr, Cg.Cg.ETask.args{args})),
          +ao => ha => u.rem.ebr.ref_args(R, h4R, tail, ctx, owned, hk, args, dst, ao, ha)),
        +head => +args => u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})),
          oh => Cg.Cg.bind_out(Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
            ao => Cg.Cg.ebr.gen_args(k, owned, nr, args, dst, ao)), oa => Cg.Cg.out.seq_pair(k, oh, oa)),
          u.eres.out.rem(R, Cg.Cg.expr(f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr}),
            u.rem.expr(R, h4R, f, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, head, nr})),
          +oh => hh => u.rem.bind_out(R, Cg.Cg.bind_args(Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
            ao => Cg.Cg.ebr.gen_args(k, owned, nr, args, dst, ao)),
            oa => Cg.Cg.out.seq_pair(k, oh, oa),
            u.rem.bind_args(R, Cg.Cg.eres.args(Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              ao => Cg.Cg.ebr.gen_args(k, owned, nr, args, dst, ao),
              u.eres.args.rem(R, Cg.Cg.expr(f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args}),
                u.rem.expr(R, h4R, f, ctx, env, Con{nr, owned}, 1n+nr, Cg.Cg.ETask.args{args})),
              +ao => ha => u.rem.ebr.gen_args(R, k, owned, nr, args, dst, ao, ha)),
            +oa => ha => u.rem.out.seq_pair(R, k, oh, oa, hh, ha))))
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Typ{_}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Min{_, _}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.All{_, _, _}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Lam{_, _}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Sig{_, _, _}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Prj{_}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Enu{_}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Mat{_, _, _}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Efq{}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Eql{_, _, _}, _}: Unit{}
    case 1n+_ Cg.Cg.ETask.expr{_, Bk.Term.Rwt{_, _, _}, _}: Unit{}

# Case-tree RemLe(252n, ...)
def u.MArmsRem(+R: Nat, +lim: Nat, m: Maybe<&2, Cg.Cg.ArmsOut>) -> Data:
  match m:
    case None{}: Unit
    case Some{Cg.Cg.ArmsOut{ss, _, _, _, _, _, _}}: S.P2(N.Le(List.length(&2, Cr.Cir.Stmt, ss), lim), u.RemLeList(R, ss))

def u.TResRem(+R: Nat, +lim: Nat, r: Cg.Cg.TRes) -> Data:
  match r:
    case Cg.Cg.TRes.one{m}: u.MOutRem(R, m)
    case Cg.Cg.TRes.arms{m}: u.MArmsRem(R, lim, m)

def u.tres.out.rem(+R: Nat, +lim: Nat, r: Cg.Cg.TRes, h: u.TResRem(R, lim, r)) -> u.MOutRem(R, Cg.Cg.tres.out(r)):
  match r:
    case Cg.Cg.TRes.one{_}: h
    case Cg.Cg.TRes.arms{_}: Unit{}

def u.tres.arms.rem(+R: Nat, +lim: Nat, r: Cg.Cg.TRes, h: u.TResRem(R, lim, r)) -> u.MArmsRem(R, lim, Cg.Cg.tres.arms(r)):
  match r:
    case Cg.Cg.TRes.arms{_}: h
    case Cg.Cg.TRes.one{_}: Unit{}

def u.rem.arms_out.cons(+R: Nat, +lim: Nat, m1: Maybe<&2, Cg.Cg.Out>, m2: Maybe<&2, Cg.Cg.ArmsOut>,
  h1: u.MOutRem(R, m1), h2: u.MArmsRem(R, lim, m2)) ->
  u.MArmsRem(R, 1n+lim, Cg.Cg.arms_out.cons(m1, m2)):
  match m1 m2:
    case Some{Cg.Cg.Out{_, _, _, _, _, _, _}} Some{Cg.Cg.ArmsOut{_, _, _, _, _, _, _}}:
      (hl, hss) = h2
      (hl, (h1, hss))
    case None{} _: Unit{}
    case Some{Cg.Cg.Out{_, _, _, _, _, _, _}} None{}: Unit{}

def u.rem.bind_arms(+R: Nat, +lim: Nat, m: Maybe<&2, Cg.Cg.ArmsOut>, f: Cg.Cg.ArmsOut -> Maybe<&2, Cg.Cg.Out>,
  hm: u.MArmsRem(R, lim, m), hf: @+a:Cg.Cg.ArmsOut -> u.MArmsRem(R, lim, Some{a}) -> u.MOutRem(R, f(a))) ->
  u.MOutRem(R, Cg.Cg.bind_arms(m, f)):
  match m:
    case None{}: Unit{}
    case Some{+a}: hf(a, hm)

def u.rem.out.if_eq(+R: Nat, +rlid: Nat, +aid: U32, oh: Cg.Cg.Out, om: Cg.Cg.Out, hh: u.OutRem(R, oh), hm: u.OutRem(R, om)) ->
  u.MOutRem(R, Cg.Cg.out.if_eq(rlid, aid, oh, om)):
  match oh om:
    case Cg.Cg.Out{_, _, _, _, _, _, _} Cg.Cg.Out{_, _, _, _, _, _, _}: (hh, hm)

def u.rem.out.if_tag(+R: Nat, +r: Nat, +tg: U32, o1: Cg.Cg.Out, o2: Cg.Cg.Out, h1: u.OutRem(R, o1), h2: u.OutRem(R, o2)) ->
  u.MOutRem(R, Cg.Cg.out.if_tag(r, tg, o1, o2)):
  match o1 o2:
    case Cg.Cg.Out{_, _, _, _, _, _, _} Cg.Cg.Out{_, _, _, _, _, _, _}: (h1, h2)

def u.rem.out.nat_sw(+R: Nat, +lim: Nat, hlim: N.Le(lim, R), +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat,
  ao: Cg.Cg.ArmsOut, or: Cg.Cg.Out, ha: u.MArmsRem(R, lim, Some{ao}), hr: u.OutRem(R, or)) ->
  u.MOutRem(R, Cg.Cg.out.nat_sw(ctx, owned, r, ao, or)):
  match ao or:
    case Cg.Cg.ArmsOut{+arm_ss, _, _, _, _, _, _} Cg.Cg.Out{sr, _, _, _, _, _, _}:
      (hl, hss) = ha
      (u.rem.switch(R, Mc.M.f(2n, Mc.M.g(r)), arm_ss, sr, N.le_trans(List.length(&2, Cr.Cir.Stmt, arm_ss), lim, R, hl, hlim), hss, hr),
       u.rem.bail(R, ctx, owned))

def u.rem.out.tup_mat(+R: Nat, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +rlab: Nat, +rpay: Nat, +rlid: Nat, +nr: Nat,
  otup: Cg.Cg.Out, ht: u.OutRem(R, otup)) -> u.OutRem(R, Cg.Cg.out.tup_mat(ctx, owned, r, rlab, rpay, rlid, nr, otup)):
  match otup:
    case Cg.Cg.Out{_, _, _, _, _, _, _}:
      +hb = u.rem.bail(R, ctx, owned)
      (((Unit{}, (Unit{}, (Unit{}, (ht, Unit{})))), hb), hb)

def u.rem.out.con_wrap(+R: Nat, +r: Nat, +rh: Nat, +rt: Nat, +nr: Nat, o: Cg.Cg.Out, ho: u.OutRem(R, o)) ->
  u.OutRem(R, Cg.Cg.out.con_wrap(r, rh, rt, nr, o)):
  match o:
    case Cg.Cg.Out{_, _, _, _, _, _, _}: (Unit{}, (Unit{}, (ho, Unit{})))

def u.rem.out.word_wrap(+R: Nat, +r: Nat, +rbit: Nat, +nr: Nat, on: Cg.Cg.Out, oc: Cg.Cg.Out, hn: u.OutRem(R, on), hc: u.OutRem(R, oc)) ->
  u.MOutRem(R, Cg.Cg.out.word_wrap(r, rbit, nr, on, oc)):
  match on oc:
    case Cg.Cg.Out{_, _, _, _, _, _, _} Cg.Cg.Out{_, _, _, _, _, _, _}: (hn, (Unit{}, (hc, Unit{})))

def u.rem.out.plain_prj(+R: Nat, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +ra: Nat, +rb: Nat, +nr: Nat,
  ob: Cg.Cg.Out, hb: u.OutRem(R, ob)) -> u.MOutRem(R, Cg.Cg.out.plain_prj(ctx, owned, r, ra, rb, nr, ob)):
  match ob:
    case Cg.Cg.Out{_, _, _, _, _, _, _}: ((Unit{}, (Unit{}, (hb, Unit{}))), u.rem.bail(R, ctx, owned))

def u.rem.out.bind_cell(+R: Nat, +k: Nat, +q: Bk.Quan, +r: Nat, +owned: List<&2, Nat>, o: Cg.Cg.Out, +ho: u.OutRem(R, o)) ->
  u.MOutRem(R, Cg.Cg.out.bind_cell(k, q, r, owned, o)):
  match o:
    case Cg.Cg.Out{+sb, _, _, _, _, _, _}:
      u.rem.pick(R, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.if(Mc.M.flag(Mc.M.g(r), Mc.F.data()), sb, Cg.Cg.stuck(k, owned)), sb,
        (ho, u.rem.stuck(R, k, owned)), ho)

def u.rem.out.bind_nat(+R: Nat, +k: Nat, +r: Nat, +sub: U32, +rn: Nat, +nr: Nat, o: Cg.Cg.Out, ho: u.OutRem(R, o)) ->
  u.MOutRem(R, Cg.Cg.out.bind_nat(k, r, sub, rn, nr, o)):
  match o:
    case Cg.Cg.Out{_, _, _, _, _, _, _}: (Unit{}, ((Unit{}, Unit{}), (ho, Unit{})))

def u.rem.out.bind_unit(+R: Nat, +ru: Nat, +nr: Nat, o: Cg.Cg.Out, ho: u.OutRem(R, o)) ->
  u.MOutRem(R, Cg.Cg.out.bind_unit(ru, nr, o)):
  match o:
    case Cg.Cg.Out{_, _, _, _, _, _, _}: (Unit{}, ho)

def u.rem.out.bind_con_tail(+R: Nat, +k: Nat, +q: Bk.Quan, +owned: List<&2, Nat>, +rt: Nat, +rn: Nat, +nr: Nat,
  o: Cg.Cg.Out, ho: u.OutRem(R, o)) -> u.MOutRem(R, Cg.Cg.out.bind_con_tail(k, q, owned, rt, rn, nr, o)):
  match o:
    case Cg.Cg.Out{+sb, _, _, _, _, _, _}:
      +mk = Mc.M.do([Mc.M.inc(rt), Mc.M.make(rn, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())),
        Mc.M.and(Mc.M.f(0n, Mc.M.g(rt)), Mc.M.c(Mc.F.data()))),
        Mc.M.shl(Mc.M.fv(Mc.M.g(rt)), Mc.M.c(13))), Mc.M.g(rt), Mc.M.c(Mc.I.lab(Mc.N.unit()))), sb])
      +hmk : u.RemLe(R, mk) = (((Unit{}, Unit{}), Unit{}), (Unit{}, (ho, Unit{})))
      u.rem.pick(R, U32.is_eq(Mc.Img.quan(q), 2), Mc.M.if(Mc.M.flag(Mc.M.g(rt), Mc.F.data()), mk, Cg.Cg.stuck(k, owned)), mk,
        (hmk, u.rem.stuck(R, k, owned)), hmk)

def u.rem.out.bind_word(+R: Nat, +k: Nat, +r: Nat, +sh: U32, +rn: Nat, +nr: Nat, o: Cg.Cg.Out, ho: u.OutRem(R, o)) ->
  u.MOutRem(R, Cg.Cg.out.bind_word(k, r, sh, rn, nr, o)):
  match o:
    case Cg.Cg.Out{_, _, _, _, _, _, _}: (Unit{}, (Unit{}, ((Unit{}, (Unit{}, Unit{})), (ho, Unit{}))))

def u.rem.out.mat_cell(+R: Nat, +ctx: Cg.Cg.Ctx, +owned: List<&2, Nat>, +r: Nat, +mid: U32,
  oh: Cg.Cg.Out, om: Cg.Cg.Out, hh: u.OutRem(R, oh), hm: u.OutRem(R, om)) ->
  u.MOutRem(R, Cg.Cg.out.mat_cell(ctx, owned, r, mid, oh, om)):
  match oh om:
    case Cg.Cg.Out{_, _, _, _, _, _, _} Cg.Cg.Out{_, _, _, _, _, _, _}: ((hh, hm), u.rem.bail(R, ctx, owned))

def u.rem.tbr.bool(+R: Nat, b: Bool, f: Unit -> Maybe<&2, Cg.Cg.Out>, g: Unit -> Maybe<&2, Cg.Cg.Out>,
  hf: u.MOutRem(R, f(Unit{})), hg: u.MOutRem(R, g(Unit{}))) -> u.MOutRem(R, Cg.Cg.tbr.bool(b, f, g)):
  match b:
    case True{}: hf
    case False{}: hg

def u.rem.tbr.nat(+R: Nat, m: Maybe<&2, Cg.Cg.NatMatch>, f: Cg.Cg.NatMatch -> Maybe<&2, Cg.Cg.Out>, g: Unit -> Maybe<&2, Cg.Cg.Out>,
  hf: @+nm:Cg.Cg.NatMatch -> u.MOutRem(R, f(nm)), hg: u.MOutRem(R, g(Unit{}))) -> u.MOutRem(R, Cg.Cg.tbr.nat(m, f, g)):
  match m:
    case Some{+nm}: hf(nm)
    case None{}: hg

def u.rem.tbr.is_mat(+R: Nat, t: Bk.Term, f: Unit -> Maybe<&2, Cg.Cg.Out>, g: Unit -> Maybe<&2, Cg.Cg.Out>,
  hf: u.MOutRem(R, f(Unit{})), hg: u.MOutRem(R, g(Unit{}))) -> u.MOutRem(R, Cg.Cg.tbr.is_mat(t, f, g)):
  match t:
    case Bk.Term.Mat{_, _, _}: hf
    case Bk.Term.Var{_}: hg
    case Bk.Term.Ref{_}: hg
    case Bk.Term.Ann{_, _}: hg
    case Bk.Term.Let{_, _, _}: hg
    case Bk.Term.Typ{_}: hg
    case Bk.Term.Min{_, _}: hg
    case Bk.Term.All{_, _, _}: hg
    case Bk.Term.Lam{_, _}: hg
    case Bk.Term.App{_, _, _}: hg
    case Bk.Term.Sig{_, _, _}: hg
    case Bk.Term.Tup{_, _, _}: hg
    case Bk.Term.Prj{_}: hg
    case Bk.Term.Enu{_}: hg
    case Bk.Term.Lab{_}: hg
    case Bk.Term.Efq{}: hg
    case Bk.Term.Eql{_, _, _}: hg
    case Bk.Term.Rfl{}: hg
    case Bk.Term.Rwt{_, _, _}: hg

def u.rem.tbr.mats(+R: Nat, ms: Cg.Cg.Mats, f: List<&2, Cg.Cg.MatArm> -> Bk.Term -> Maybe<&2, Cg.Cg.Out>,
  hf: @+arms:List<&2, Cg.Cg.MatArm> -> @+miss:Bk.Term -> u.MOutRem(R, f(arms, miss))) ->
  u.MOutRem(R, Cg.Cg.tbr.mats(ms, f)):
  match ms:
    case Cg.Cg.Mats{+arms, +miss}: hf(arms, miss)

def u.rem.tbr.con_word(+R: Nat, mc: Maybe<&2, Bk.Term>, mwn: Maybe<&2, Bk.Term>, mwc: Maybe<&2, Bk.Term>,
  on_con: Bk.Term -> Maybe<&2, Cg.Cg.Out>, on_word: Bk.Term -> Bk.Term -> Maybe<&2, Cg.Cg.Out>, on_none: Unit -> Maybe<&2, Cg.Cg.Out>,
  hc: @+bc:Bk.Term -> u.MOutRem(R, on_con(bc)),
  hw: @+bn:Bk.Term -> @+bc:Bk.Term -> u.MOutRem(R, on_word(bn, bc)),
  hn: u.MOutRem(R, on_none(Unit{}))) -> u.MOutRem(R, Cg.Cg.tbr.con_word(mc, mwn, mwc, on_con, on_word, on_none)):
  match mc mwn mwc:
    case Some{+bc} _ _: hc(bc)
    case None{} Some{+bnil} Some{Bk.Term.Prj{+bcon2}}: hw(bnil, bcon2)
    case None{} None{} _: hn
    case None{} Some{_} None{}: hn
    case None{} Some{_} Some{Bk.Term.Var{_}}: hn
    case None{} Some{_} Some{Bk.Term.Ref{_}}: hn
    case None{} Some{_} Some{Bk.Term.Ann{_, _}}: hn
    case None{} Some{_} Some{Bk.Term.Let{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Typ{_}}: hn
    case None{} Some{_} Some{Bk.Term.Min{_, _}}: hn
    case None{} Some{_} Some{Bk.Term.All{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Lam{_, _}}: hn
    case None{} Some{_} Some{Bk.Term.App{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Sig{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Tup{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Enu{_}}: hn
    case None{} Some{_} Some{Bk.Term.Lab{_}}: hn
    case None{} Some{_} Some{Bk.Term.Mat{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Efq{}}: hn
    case None{} Some{_} Some{Bk.Term.Eql{_, _, _}}: hn
    case None{} Some{_} Some{Bk.Term.Rfl{}}: hn
    case None{} Some{_} Some{Bk.Term.Rwt{_, _, _}}: hn

def u.rem.tbr.nat_match(+R: Nat, nm: Cg.Cg.NatMatch, f: List<&2, Bk.Term> -> Bk.Term -> U32 -> Maybe<&2, Cg.Cg.Out>,
  hf: @+arms:List<&2, Bk.Term> -> @+rest:Bk.Term -> @+cnt:U32 -> u.MOutRem(R, f(arms, rest, cnt))) ->
  u.MOutRem(R, Cg.Cg.tbr.nat_match(nm, f)):
  match nm:
    case Cg.Cg.NatMatch{+arms, +rest, +cnt}: hf(arms, rest, cnt)

def u.rem.tbr.env_var(+R: Nat, m: Maybe<&2, Nat>, f: Nat -> Maybe<&2, Cg.Cg.Out>,
  hf: @+r:Nat -> u.MOutRem(R, f(r))) -> u.MOutRem(R, Cg.Cg.tbr.env_var(m, f)):
  match m:
    case None{}: Unit{}
    case Some{+r}: hf(r)

def u.rem.tbr.scruts(+R: Nat, +lim: Nat, scruts: List<&2, Cg.Cg.Scrut>,
  on_nil: Unit -> Cg.Cg.TRes, on_con: Cg.Cg.Scrut -> List<&2, Cg.Cg.Scrut> -> Cg.Cg.TRes,
  hn: u.TResRem(R, lim, on_nil(Unit{})), hc: @+s:Cg.Cg.Scrut -> @+rest:List<&2, Cg.Cg.Scrut> -> u.TResRem(R, lim, on_con(s, rest))) ->
  u.TResRem(R, lim, Cg.Cg.tbr.scruts(scruts, on_nil, on_con)):
  match scruts:
    case Nil{}: hn
    case Con{+s, +rest}: hc(s, rest)

def u.rem.tbr.mat_scruts(+R: Nat, +lim: Nat, scruts: List<&2, Cg.Cg.Scrut>,
  on_nil: Unit -> Cg.Cg.TRes, on_unit: List<&2, Cg.Cg.Scrut> -> Cg.Cg.TRes,
  on_cell: Nat -> List<&2, Cg.Cg.Scrut> -> Cg.Cg.TRes, on_other: Unit -> Cg.Cg.TRes,
  hn: u.TResRem(R, lim, on_nil(Unit{})),
  hu: @+rest:List<&2, Cg.Cg.Scrut> -> u.TResRem(R, lim, on_unit(rest)),
  hc: @+r:Nat -> @+rest:List<&2, Cg.Cg.Scrut> -> u.TResRem(R, lim, on_cell(r, rest)),
  ho: u.TResRem(R, lim, on_other(Unit{}))) ->
  u.TResRem(R, lim, Cg.Cg.tbr.mat_scruts(scruts, on_nil, on_unit, on_cell, on_other)):
  match scruts:
    case Nil{}: hn
    case Con{Cg.Cg.Scrut.unit{}, +rest}: hu(rest)
    case Con{Cg.Cg.Scrut.cell{+r}, +rest}: hc(r, rest)
    case Con{Cg.Cg.Scrut.nat_rem{_, _}, _}: ho
    case Con{Cg.Cg.Scrut.con_pair{_, _}, _}: ho
    case Con{Cg.Cg.Scrut.con_tail{_}, _}: ho
    case Con{Cg.Cg.Scrut.word_val{_, _}, _}: ho
    case Con{Cg.Cg.Scrut.word_tail{_, _}, _}: ho

def u.tres.widen(+R: Nat, +l1: Nat, +l2: Nat, hl: N.Le(l1, l2), r: Cg.Cg.TRes, h: u.TResRem(R, l1, r)) ->
  u.TResRem(R, l2, r):
  match r:
    case Cg.Cg.TRes.one{_}: h
    case Cg.Cg.TRes.arms{m}:
      match m:
        case None{}: Unit{}
        case Some{Cg.Cg.ArmsOut{ss, _, _, _, _, _, _}}:
          (h1, h2) = h
          (N.le_trans(List.length(&2, Cr.Cir.Stmt, ss), l1, l2, h1, hl), h2)

def u.rem.tree.app_body(+R: Nat, +h4R: N.Le(4n, R), +f: Nat, +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>,
  +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat,
  +aq: Bk.Quan, +fn: Bk.Term, +arg: Bk.Term,
  ih: u.TResRem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))) ->
  u.MOutRem(R, Cg.Cg.tbr.bool(List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)),
    _ => Cg.Cg.tbr.bool(El.Quan.live(aq) && Cg.Cg.takes_term(fn),
      _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))),
      _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
    _ => None{})):
  u.rem.tbr.bool(R, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)),
    _ => Cg.Cg.tbr.bool(El.Quan.live(aq) && Cg.Cg.takes_term(fn),
      _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))),
      _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))),
    _ => None{},
    u.rem.tbr.bool(R, El.Quan.live(aq) && Cg.Cg.takes_term(fn),
      _ => Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})), oa =>
        Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})), ob =>
          Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob))),
      _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr})),
      u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})),
        oa => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})),
          ob => Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob)),
        u.eres.out.rem(R, Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr}),
          u.rem.expr(R, h4R, 128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, arg, nr})),
        +oa => ha => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn})),
          ob => Cg.Cg.out.seq_bounded(Cg.Cg.ctx.arity(ctx), oa, ob),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}), ih),
          +ob => hb => u.rem.out.seq_bounded(R, Cg.Cg.ctx.arity(ctx), oa, ob, ha, hb))),
      u.eres.out.rem(R, Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}),
        u.rem.expr(R, h4R, 128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, arg}, nr}))), Unit{})

def u.rem.tree.leaf_body(+R: Nat, +h4R: N.Le(4n, R), +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>,
  +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, +leaf: Bk.Term) ->
  u.MOutRem(R, Cg.Cg.tbr.bool(List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)),
    _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, leaf, nr})),
    _ => None{})):
  u.rem.tbr.bool(R, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)),
    _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, leaf, nr})),
    _ => None{},
    u.eres.out.rem(R, Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, leaf, nr}),
      u.rem.expr(R, h4R, 128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, leaf, nr})), Unit{})

def u.rem.tree(+R: Nat, +h4R: N.Le(4n, R), fuel: Nat, +hfR: N.Le(fuel, R), +ctx: Cg.Cg.Ctx, +env: List<&2, Nat>,
  +scruts: List<&2, Cg.Cg.Scrut>, +owned: List<&2, Nat>, +next_p: Nat, +nr: Nat, task: Cg.Cg.TTask) ->
  u.TResRem(R, fuel, Cg.Cg.tree(fuel, ctx, env, scruts, owned, next_p, nr, task)):
  match fuel task:
    case 0n Cg.Cg.TTask.nat_arms{_}: Unit{}
    case 0n Cg.Cg.TTask.tree{_}: Unit{}
    case 0n Cg.Cg.TTask.mat_chain{_, _, _, _, _, _}: Unit{}
    case 0n Cg.Cg.TTask.bind{_, _, _}: Unit{}
    case 0n Cg.Cg.TTask.prj{_, _}: Unit{}
    case 1n+_ Cg.Cg.TTask.nat_arms{Nil{}}: (Unit{}, Unit{})
    case 1n+(+f) Cg.Cg.TTask.nat_arms{Con{+arm, +rest}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.arms_out.cons(R, f,
        Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm})),
        Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest})),
        u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm}),
          u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{arm})),
        u.tres.arms.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest}),
          u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{rest})))
    case 1n+(+f) Cg.Cg.TTask.mat_chain{+rlab, +rpay, _, _, Nil{}, +miss}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.tres.widen(R, f, 1n+f, N.le_succ(f, f, N.le_refl(f)),
        Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{miss}),
        u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{rlab}, Con{Cg.Cg.Scrut.cell{rpay}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{miss}))
    case 1n+(+f) Cg.Cg.TTask.mat_chain{+rlab, +rpay, +rlid, +sm, Con{Cg.Cg.MatArm{+aid, +body}, +rest}, +miss}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      +is_skip = (U32.is_eq(sm, 1) && U32.is_eq(aid, Mc.N.con())) ||
        (U32.is_eq(sm, 2) && (U32.is_eq(aid, Mc.N.wnil()) || U32.is_eq(aid, Mc.N.wcon())))
      u.rem.bind_out(R, Cg.Cg.tbr.bool(is_skip,
        _ => Some{Cg.Cg.Out{Cg.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
        _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))),
        oh => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})),
          om => Cg.Cg.out.if_eq(rlid, aid, oh, om)),
        u.rem.tbr.bool(R, is_skip,
          _ => Some{Cg.Cg.Out{Cg.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}},
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
          u.rem.bail(R, ctx, owned),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body}),
            u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{rpay}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))),
        +oh => hh => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})),
          om => Cg.Cg.out.if_eq(rlid, aid, oh, om),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss}),
            u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.mat_chain{rlab, rpay, rlid, sm, rest, miss})),
          +om => hm => u.rem.out.if_eq(R, rlid, aid, oh, om, hh, hm)))
    case 1n+(+f) Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.cell{+r}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        o => Cg.Cg.out.bind_cell(Cg.Cg.ctx.arity(ctx), q, r, owned, o),
        u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body}),
          u.rem.tree(R, h4R, f, hff, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        +o => ho => u.rem.out.bind_cell(R, Cg.Cg.ctx.arity(ctx), q, r, owned, o, ho))
    case 1n+(+f) Cg.Cg.TTask.bind{_, Cg.Cg.Scrut.nat_rem{+r, +sub}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.tbr.bool(R, U32.is_zero(sub),
        _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
          o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o)),
        u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body}),
          u.rem.tree(R, h4R, f, hff, ctx, Con{r, env}, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{body})),
        u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
          o => Cg.Cg.out.bind_nat(Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}),
            u.rem.tree(R, h4R, f, hff, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
          +o => ho => u.rem.out.bind_nat(R, Cg.Cg.ctx.arity(ctx), r, sub, nr, nr, o, ho)))
    case 1n+(+f) Cg.Cg.TTask.bind{_, Cg.Cg.Scrut.unit{}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        o => Cg.Cg.out.bind_unit(nr, nr, o),
        u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, Cg.Cg.TTask.tree{body}),
          u.rem.tree(R, h4R, f, hff, ctx, Con{nr, env}, scruts, owned, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        +o => ho => u.rem.out.bind_unit(R, nr, nr, o, ho))
    case 1n+(+f) Cg.Cg.TTask.bind{+q, Cg.Cg.Scrut.con_tail{+rt}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        o => Cg.Cg.out.bind_con_tail(Cg.Cg.ctx.arity(ctx), q, owned, rt, nr, nr, o),
        u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}),
          u.rem.tree(R, h4R, f, hff, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        +o => ho => u.rem.out.bind_con_tail(R, Cg.Cg.ctx.arity(ctx), q, owned, rt, nr, nr, o, ho))
    case 1n+(+f) Cg.Cg.TTask.bind{_, Cg.Cg.Scrut.word_val{+r, +sh}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        o => Cg.Cg.out.bind_word(Cg.Cg.ctx.arity(ctx), r, sh, nr, nr, o),
        u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}),
          u.rem.tree(R, h4R, f, hff, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
        +o => ho => u.rem.out.bind_word(R, Cg.Cg.ctx.arity(ctx), r, sh, nr, nr, o, ho))
    case 1n+_ Cg.Cg.TTask.bind{_, Cg.Cg.Scrut.word_tail{_, _}, _}:
      u.rem.bail(R, ctx, owned)
    case 1n+_ Cg.Cg.TTask.bind{_, Cg.Cg.Scrut.con_pair{_, _}, _}:
      u.rem.bail(R, ctx, owned)
    case 1n+(+f) Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_pair{+rh, +rt}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.tres.widen(R, f, 1n+f, N.le_succ(f, f, N.le_refl(f)),
        Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}),
        u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{rh}, Con{Cg.Cg.Scrut.con_tail{rt}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))
    case 1n+(+f) Cg.Cg.TTask.prj{Cg.Cg.Scrut.con_tail{+rt}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.tres.widen(R, f, 1n+f, N.le_succ(f, f, N.le_refl(f)),
        Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}),
        u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{rt}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))
    case 1n+(+f) Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_tail{+r, +sh}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.tres.widen(R, f, 1n+f, N.le_succ(f, f, N.le_refl(f)),
        Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}),
        u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.word_val{r, sh}, Con{Cg.Cg.Scrut.unit{}, scruts}}, owned, next_p, nr, Cg.Cg.TTask.tree{body}))
    case 1n+(+f) Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{+r}, +body}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.tbr.nat(R, Cg.Cg.peel_nat(16n, Bk.Term.Prj{body}, 0n, Nil{}),
        nm => Cg.Cg.tbr.nat_match(nm, arms => rest => +cnt =>
          Cg.Cg.bind_arms(Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{arms})), ao =>
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
              owned, next_p, nr, Cg.Cg.TTask.tree{rest})), or => Cg.Cg.out.nat_sw(ctx, owned, r, ao, or)))),
        _ => Cg.Cg.tbr.is_mat(body,
          _ => Cg.Cg.tbr.mats(Cg.Cg.collect_mats(body, Cg.Cg.ctx.ids(ctx)), +arms => +miss =>
            Cg.Cg.tbr.con_word(Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()),
              bcon => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
              bnil => bcon2 => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                    Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))))),
              _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
                Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))),
          _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
            owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})), ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob))),
        +nm => u.rem.tbr.nat_match(R, nm, arms => rest => +cnt =>
          Cg.Cg.bind_arms(Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{arms})), ao =>
            Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
              owned, next_p, nr, Cg.Cg.TTask.tree{rest})), or => Cg.Cg.out.nat_sw(ctx, owned, r, ao, or))),
          +arms => +rest => +cnt => u.rem.bind_arms(R, f, Cg.Cg.tres.arms(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{arms})),
            ao => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
              owned, next_p, nr, Cg.Cg.TTask.tree{rest})), or => Cg.Cg.out.nat_sw(ctx, owned, r, ao, or)),
            u.tres.arms.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{arms}),
              u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.nat_arms{arms})),
            +ao => ha => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
              owned, next_p, nr, Cg.Cg.TTask.tree{rest})), or => Cg.Cg.out.nat_sw(ctx, owned, r, ao, or),
              u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
                owned, next_p, nr, Cg.Cg.TTask.tree{rest}),
                u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.nat_rem{r, cnt}, Cg.Cg.push_units(U32.to_nat(cnt), scruts)},
                  owned, next_p, nr, Cg.Cg.TTask.tree{rest})),
              +or => hr => u.rem.out.nat_sw(R, f, hff, ctx, owned, r, ao, or, ha, hr)))),
        u.rem.tbr.is_mat(R, body,
          _ => Cg.Cg.tbr.mats(Cg.Cg.collect_mats(body, Cg.Cg.ctx.ids(ctx)), +arms => +miss =>
            Cg.Cg.tbr.con_word(Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()),
              bcon => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
              bnil => bcon2 => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                    Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))))),
              _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
                Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}))),
          _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
            owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})), ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob)),
          u.rem.tbr.mats(R, Cg.Cg.collect_mats(body, Cg.Cg.ctx.ids(ctx)), +arms => +miss =>
            Cg.Cg.tbr.con_word(Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()),
              bcon => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
              bnil => bcon2 => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                    Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))))),
              _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
                Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)})),
            +arms => +miss => u.rem.tbr.con_word(R, Cg.Cg.find_arm(arms, Mc.N.con()), Cg.Cg.find_arm(arms, Mc.N.wnil()), Cg.Cg.find_arm(arms, Mc.N.wcon()),
              bcon => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
              bnil => bcon2 => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})), otup =>
                Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                    Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))))),
              _ => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})), otup =>
                Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)}),
              +bcon => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})),
                otup => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))),
                u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss}),
                  u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 1, arms, miss})),
                +otup => htup => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  oc => Cg.Cg.out.if_tag(r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc), Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)),
                  u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon}),
                    u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.con_pair{nr, 1n+nr}, scruts}, owned, next_p, 2n+nr, Cg.Cg.TTask.tree{bcon})),
                  +oc => hc => u.rem.out.if_tag(R, r, Mc.T.con(), Cg.Cg.out.con_wrap(r, nr, 1n+nr, nr, oc),
                    Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup),
                    u.rem.out.con_wrap(R, r, nr, 1n+nr, nr, oc, hc),
                    u.rem.out.tup_mat(R, ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup, htup)))),
              +bnil => +bcon2 => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr,
                Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})),
                otup => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})), on =>
                  Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                    Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))))),
                u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss}),
                  u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 2, arms, miss})),
                +otup => htup => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})),
                  on => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})), oc =>
                    Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)))),
                  u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil}),
                    u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.unit{}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{bnil})),
                  +on => hn => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                    owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})),
                    oc => Cg.Cg.bind_out(Cg.Cg.out.word_wrap(r, nr, nr, on, oc), ow =>
                      Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup))),
                    u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                      owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2}),
                      u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.word_tail{r, 1}, scruts}},
                        owned, next_p, 1n+nr, Cg.Cg.TTask.tree{bcon2})),
                    +oc => hc => u.rem.bind_out(R, Cg.Cg.out.word_wrap(r, nr, nr, on, oc),
                      ow => Cg.Cg.out.if_tag(r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)),
                      u.rem.out.word_wrap(R, r, nr, nr, on, oc, hn, hc),
                      +ow => hw => u.rem.out.if_tag(R, r, Mc.T.word(), ow, Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup),
                        hw, u.rem.out.tup_mat(R, ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup, htup)))))),
              u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
                otup => Some{Cg.Cg.out.tup_mat(ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup)},
                u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss}),
                  u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, 3n+nr, Cg.Cg.TTask.mat_chain{nr, 1n+nr, 2n+nr, 0, arms, miss})),
                +otup => htup => u.rem.out.tup_mat(R, ctx, owned, r, nr, 1n+nr, 2n+nr, nr, otup, htup)))),
          u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
            owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})), ob => Cg.Cg.out.plain_prj(ctx, owned, r, nr, 1n+nr, nr, ob),
            u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
              owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body}),
              u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Con{Cg.Cg.Scrut.cell{1n+nr}, scruts}},
                owned, next_p, 2n+nr, Cg.Cg.TTask.tree{body})),
            +ob => hb => u.rem.out.plain_prj(R, ctx, owned, r, nr, 1n+nr, nr, ob, hb))))
    case 1n+_ Cg.Cg.TTask.prj{Cg.Cg.Scrut.unit{}, _}:
      u.rem.bail(R, ctx, owned)
    case 1n+_ Cg.Cg.TTask.prj{Cg.Cg.Scrut.nat_rem{_, _}, _}:
      u.rem.bail(R, ctx, owned)
    case 1n+_ Cg.Cg.TTask.prj{Cg.Cg.Scrut.word_val{_, _}, _}:
      u.rem.bail(R, ctx, owned)
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.Lam{+q, +body}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.tbr.scruts(R, 1n+f, scruts,
        _ => Cg.Cg.TRes.one{Cg.Cg.tbr.bool(Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{next_p}, body})),
          _ => None{})},
        s => rest => Cg.Cg.TRes.one{Cg.Cg.tbr.bool(El.Quan.live(q),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.bind{q, s, body})),
          _ => None{})},
        u.rem.tbr.bool(R, Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{next_p}, body})),
          _ => None{},
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{next_p}, body}),
            u.rem.tree(R, h4R, f, hff, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.bind{q, Cg.Cg.Scrut.cell{next_p}, body})), Unit{}),
        +s => +rest => u.rem.tbr.bool(R, El.Quan.live(q),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.bind{q, s, body})),
          _ => None{},
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.bind{q, s, body}),
            u.rem.tree(R, h4R, f, hff, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.bind{q, s, body})), Unit{}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.Prj{+body}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.tbr.scruts(R, 1n+f, scruts,
        _ => Cg.Cg.TRes.one{Cg.Cg.tbr.bool(Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{next_p}, body})),
          _ => None{})},
        s => rest => Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.prj{s, body}),
        u.rem.tbr.bool(R, Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{next_p}, body})),
          _ => None{},
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{next_p}, body}),
            u.rem.tree(R, h4R, f, hff, ctx, env, Nil{}, owned, 1n+next_p, nr, Cg.Cg.TTask.prj{Cg.Cg.Scrut.cell{next_p}, body})), Unit{}),
        +s => +rest =>
          +hr = u.rem.tree(R, h4R, f, hff, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.prj{s, body})
          u.tres.widen(R, f, 1n+f, N.le_succ(f, f, N.le_refl(f)), Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.prj{s, body}), hr))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.Mat{+mk, +h, +m}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      +mid = Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), mk)
      u.rem.tbr.mat_scruts(R, 1n+f, scruts,
        _ => Cg.Cg.TRes.one{None{}},
        +rest => Cg.Cg.TRes.one{Cg.Cg.tbr.bool(U32.is_eq(mid, Mc.N.unit()),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})))},
        +r => +rest => Cg.Cg.TRes.one{Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})), oh =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})), om =>
            Cg.Cg.out.mat_cell(ctx, owned, r, mid, oh, om)))},
        _ => Cg.Cg.TRes.one{Some{Cg.Cg.Out{Cg.Cg.bail(ctx, owned), nr, 0, True{}, False{}, False{}, False{}}}},
        Unit{},
        +rest => u.rem.tbr.bool(R, U32.is_eq(mid, Mc.N.unit()),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})),
          _ => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h}),
            u.rem.tree(R, h4R, f, hff, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}),
            u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.unit{}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}))),
        +r => +rest => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})),
          oh => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})),
            om => Cg.Cg.out.mat_cell(ctx, owned, r, mid, oh, om)),
          u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h}),
            u.rem.tree(R, h4R, f, hff, ctx, env, rest, owned, next_p, nr, Cg.Cg.TTask.tree{h})),
          +oh => hh => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})),
            om => Cg.Cg.out.mat_cell(ctx, owned, r, mid, oh, om),
            u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m}),
              u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{r}, rest}, owned, next_p, nr, Cg.Cg.TTask.tree{m})),
            +om => hm => u.rem.out.mat_cell(R, ctx, owned, r, mid, oh, om, hh, hm))),
        u.rem.bail(R, ctx, owned))
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Efq{}}:
      u.rem.tbr.bool(R, Bool.not(List.is_empty(&2, Cg.Cg.Scrut, scruts)) || Nat.is_lt(next_p, Cg.Cg.ctx.arity(ctx)),
        _ => Some{Cg.Cg.Out{Cg.Cg.stuck(Cg.Cg.ctx.arity(ctx), owned), nr, 0, True{}, False{}, False{}, False{}}},
        _ => None{}, u.rem.stuck(R, Cg.Cg.ctx.arity(ctx), owned), Unit{})
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.Ann{+x, _}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.tres.widen(R, f, 1n+f, N.le_succ(f, f, N.le_refl(f)), Cg.Cg.tree(f, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{x}),
        u.rem.tree(R, h4R, f, hff, ctx, env, scruts, owned, next_p, nr, Cg.Cg.TTask.tree{x}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.Let{+q, +v, +body}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.ebr.live(R, El.Quan.live(q), _ =>
        Cg.Cg.bind_out(Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})), ov =>
          Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})), ob =>
            Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob))),
        u.rem.bind_out(R, Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
          ov => Cg.Cg.bind_out(Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
            ob => Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob)),
          u.eres.out.rem(R, Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr}),
            u.rem.expr(R, h4R, 128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{False{}, v, nr})),
          +ov => hv => u.rem.bind_out(R, Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
            ob => Cg.Cg.out.join_let(True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob),
            u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body}),
              u.rem.tree(R, h4R, f, hff, ctx, Con{nr, env}, scruts, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{body})),
            +ob => hb => u.rem.out.join_let(R, True{}, Cg.Cg.ctx.arity(ctx), q, nr, owned, ov, ob, hv, hb))))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Var{+vi}}}:
      +hff : N.Le(f, R) = N.weaken(f, R, hfR)
      u.rem.tbr.bool(R, Cg.Cg.app_takes(fn),
        _ => Cg.Cg.tbr.bool(El.Quan.live(aq),
          _ => Cg.Cg.tbr.env_var(Cg.Cg.env.get(env, vi),
            rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))),
          _ => None{}),
        _ => Cg.Cg.tbr.bool(List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)),
          _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})),
          _ => None{}),
        u.rem.tbr.bool(R, El.Quan.live(aq),
          _ => Cg.Cg.tbr.env_var(Cg.Cg.env.get(env, vi),
            rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))),
          _ => None{},
          u.rem.tbr.env_var(R, Cg.Cg.env.get(env, vi),
            rv => Cg.Cg.tres.out(Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn})),
            +rv => u.tres.out.rem(R, f, Cg.Cg.tree(f, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}),
              u.rem.tree(R, h4R, f, hff, ctx, env, Con{Cg.Cg.Scrut.cell{rv}, scruts}, owned, next_p, nr, Cg.Cg.TTask.tree{fn}))), Unit{}),
        u.rem.tbr.bool(R, List.is_empty(&2, Cg.Cg.Scrut, scruts) && Nat.is_eq(next_p, Cg.Cg.ctx.arity(ctx)),
          _ => Cg.Cg.eres.out(Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})),
          _ => None{},
          u.eres.out.rem(R, Cg.Cg.expr(128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr}),
            u.rem.expr(R, h4R, 128n, ctx, env, owned, 1n+nr, Cg.Cg.ETask.expr{True{}, Bk.Term.App{aq, fn, Bk.Term.Var{vi}}, nr})), Unit{}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ref{a}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ref{a},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Ann{a, b}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Ann{a, b},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Let{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Let{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Typ{a}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Typ{a},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Min{a, b}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Min{a, b},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.All{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.All{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lam{a, b}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lam{a, b},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.App{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.App{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Sig{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Sig{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Tup{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Tup{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Prj{a}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Prj{a},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Enu{a}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Enu{a},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Lab{a}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Lab{a},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Mat{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Mat{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Efq{}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Efq{},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Eql{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Eql{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rfl{}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rfl{},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+(+f) Cg.Cg.TTask.tree{Bk.Term.App{+aq, +fn, Bk.Term.Rwt{a, b, c}}}:
      u.rem.tree.app_body(R, h4R, f, ctx, env, scruts, owned, next_p, nr, aq, fn, Bk.Term.Rwt{a, b, c},
        u.rem.tree(R, h4R, f, N.weaken(f, R, hfR), ctx, env, Con{Cg.Cg.Scrut.cell{nr}, Nil{}}, Con{nr, owned}, next_p, 1n+nr, Cg.Cg.TTask.tree{fn}))
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Var{a}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Var{a})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Ref{a}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Ref{a})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Typ{a}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Typ{a})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Min{a, b}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Min{a, b})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.All{a, b, c}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.All{a, b, c})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Sig{a, b, c}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Sig{a, b, c})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Tup{a, b, c}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Tup{a, b, c})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Enu{a}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Enu{a})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Lab{a}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Lab{a})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Eql{a, b, c}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Eql{a, b, c})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Rfl{}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Rfl{})
    case 1n+_ Cg.Cg.TTask.tree{Bk.Term.Rwt{a, b, c}}:
      u.rem.tree.leaf_body(R, h4R, ctx, env, scruts, owned, next_p, nr, Bk.Term.Rwt{a, b, c})

def u.rem.wrap_body(+R: Nat, +k: Nat, ul: Bool, +body: Cr.Cir.Stmt, hb: u.RemLe(R, body)) ->
  u.RemLe(R, Cg.Cg.wrap_body(k, ul, body)):
  match ul:
    case False{}: (Unit{}, (Unit{}, (hb, Unit{})))
    case True{}: (Unit{}, (Unit{}, ((Unit{}, (hb, Unit{})), Unit{})))

# Loop invariant for Cg.compile_defs: every compiled def satisfies u.RemLe(252n, body)
def u.RemFuncs(+R: Nat, fs: List<&2, Cg.Cg.Compiled>) -> Data:
  match fs:
    case Nil{}: Unit
    case Con{Cg.Cg.Compiled{Cr.Cir.Func{_, _, body, _, _}, _}, rest}:
      S.P2(u.RemLe(R, body), u.RemFuncs(R, rest))

def u.RemAcc(+R: Nat, acc: Cg.Cg.LoopAcc) -> Data:
  match acc:
    case Cg.Cg.LoopAcc{_, _, _, _, _, fs}: u.RemFuncs(R, fs)

def u.rem.compile_def.commit(+R: Nat, ok: Bool, +cid: U32, +bud0: U32, +bud1: U32, +seen: Mc.Img.Trie,
  +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>, +k: List<&2, Word(8n)>,
  +info: U32, +smeta: U32, +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +ar: Nat,
  hb: u.RemLe(R, body), hfs: u.RemFuncs(R, funcs)) ->
  u.RemAcc(R, Cg.Cg.compile_def.commit(ok, cid, bud0, bud1, seen, cg, meta, funcs, k, info, smeta,
    Cr.Cir.Func{p, regs, body, ret, oom}, ar)):
  match ok:
    case False{}: hfs
    case True{}: (hb, hfs)

def u.rem.compile_def.built(+R: Nat, res: Maybe<&2, Cg.Cg.Out>, +k: List<&2, Word(8n)>, +ar: Nat, +qm: U32, +smeta: U32,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  hres: u.MOutRem(R, res), hfs: u.RemFuncs(R, funcs)) ->
  u.RemAcc(R, Cg.Cg.compile_def.built(res, k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs)):
  match res:
    case None{}: hfs
    case Some{Cg.Cg.Out{+body, +mr, +dp, _, +ue, +ul, +hnt}}:
      +wrapped = Cg.Cg.wrap_body(ar, ul, body)
      +bud1 = Cg.Cg.spend.stmt(wrapped, Cg.Cg.spend.nat(15n, bud))
      +info = Cg.Cg.pack_info(cid, ar, qm, dp, Bool.not(ue), hnt)
      u.rem.compile_def.commit(R, U32.is_ne(bud1, 0) && Nat.is_le(Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), 64n), cid, bud, bud1, seen, cg, meta, funcs, k, info, smeta,
        ar, Cg.Cg.nat_max(mr, Cg.Cg.r.first(ar)), wrapped, [Mc.M.g(Cg.Cg.r.st(ar)), Mc.M.g(Cg.Cg.r.res(ar))], [0, 0], ar,
        u.rem.wrap_body(R, ar, ul, body, hres), hfs)

def u.rem.compile_def.sig(+R: Nat, +h4R: N.Le(4n, R), +h128R: N.Le(128n, R),
  sr: Cg.Cg.SigRes, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  hfs: u.RemFuncs(R, funcs)) ->
  u.RemAcc(R, Cg.Cg.compile_def.sig(sr, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)):
  match sr:
    case Cg.Cg.SigRes.ok{+ar, +qm}:
      +smeta = Cg.Cg.pack_meta(cid, ar, qm)
      +ctx : Cg.Cg.Ctx = Cg.Cg.Ctx{k, at, smeta, ar, qm, ids, refs, rc, meta, consts, cg}
      u.rem.compile_def.built(R, Cg.Cg.tres.out(Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})),
        k, ar, qm, smeta, cid, bud, seen, cg, meta, funcs,
        u.tres.out.rem(R, 128n, Cg.Cg.tree(128n, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v}),
          u.rem.tree(R, h4R, 128n, h128R, ctx, Nil{}, Nil{}, Nil{}, 0n, Cg.Cg.r.first(ar), Cg.Cg.TTask.tree{v})), hfs)
    case Cg.Cg.SigRes.bad{}: hfs
    case Cg.Cg.SigRes.any{}: hfs

def u.rem.compile_def.if(+R: Nat, +h4R: N.Le(4n, R), +h128R: N.Le(128n, R),
  ok: Bool, +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +cid: U32, +bud: U32, +seen: Mc.Img.Trie, +cg: Mc.Img.Trie, +meta: Mc.Img.Trie, +funcs: List<&2, Cg.Cg.Compiled>,
  hfs: u.RemFuncs(R, funcs)) ->
  u.RemAcc(R, Cg.Cg.compile_def.if(ok, k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs)):
  match ok:
    case False{}: hfs
    case True{}: u.rem.compile_def.sig(R, h4R, h128R, Cg.Cg.sig.go(v, 0n, 0n, 0), k, v, at, ids, refs, rc, consts, cid, bud, seen, cg, meta, funcs, hfs)

def u.rem.compile_def(+R: Nat, +h4R: N.Le(4n, R), +h128R: N.Le(128n, R),
  +k: List<&2, Word(8n)>, +v: Bk.Term, +at: U32, +sz: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  acc: Cg.Cg.LoopAcc, hacc: u.RemAcc(R, acc)) ->
  u.RemAcc(R, Cg.Cg.compile_def(k, v, at, sz, ids, refs, rc, consts, acc)):
  match acc:
    case Cg.Cg.LoopAcc{+cid, +bud, +seen, +cg, +meta, +funcs}:
      +is_dup = U32.is_ne(Mc.Img.trie.find(seen, k), 0)
      +seen1 = Mc.Img.trie.add(seen, k, 1)
      +is_prim = U32.is_ne(U32.and(Mc.Img.trie.find(meta, k), 255), 0)
      +ok_size = U32.is_le(sz, 640) && U32.is_lt(cid, 8000)
      u.rem.compile_def.if(R, h4R, h128R, Bool.not(is_dup) && Bool.not(is_prim) && ok_size && Cg.Cg.takes_term(v),
        k, v, at, ids, refs, rc, consts, cid, bud, seen1, cg, meta, funcs, hacc)

def u.rem.compile_defs(+R: Nat, +h4R: N.Le(4n, R), +h128R: N.Le(128n, R),
  ds: List<&2, Bk.Def>, es: List<&2, Mc.Img.Def>,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +consts: Mc.Img.Trie,
  +acc: Cg.Cg.LoopAcc, hacc: u.RemAcc(R, acc)) ->
  u.RemAcc(R, Cg.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc)):
  match ds es:
    case Con{Bk.Def{+k, _, +v, _}, rds} Con{Mc.Img.Def{_, +at, +upto}, res}:
      u.rem.compile_defs(R, h4R, h128R, rds, res, ids, refs, rc, consts,
        Cg.Cg.compile_def(k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc),
        u.rem.compile_def(R, h4R, h128R, k, v, at, U32.sub(upto, at), ids, refs, rc, consts, acc, hacc))
    case Nil{} Nil{}: hacc
    case Nil{} Con{_, _}: hacc
    case Con{Bk.Def{_, _, _, _}, _} Nil{}: hacc

def u.rem.rev_go(+R: Nat, xs: List<&2, Cg.Cg.Compiled>, +acc: List<&2, Cg.Cg.Compiled>,
  hx: u.RemFuncs(R, xs), ha: u.RemFuncs(R, acc)) ->
  u.RemFuncs(R, List.reverse.go(&2, Cg.Cg.Compiled, xs, acc)):
  match xs:
    case Nil{}: ha
    case Con{Cg.Cg.Compiled{Cr.Cir.Func{p, r, b, rt, o}, ar}, rest}:
      (h1, hr) = hx
      u.rem.rev_go(R, rest, Con{Cg.Cg.Compiled{Cr.Cir.Func{p, r, b, rt, o}, ar}, acc}, hr, (h1, ha))

# Assembling H.funcs.dep.ok and H.funcs.regs.ok for Cg.compile(ds)
def u.fdep.mono(fs: List<&2, Cr.Cir.Func>, +M1: U32, +M2: U32, +hM: N.Le(U32.to_nat(M1), U32.to_nat(M2)),
  h: H.funcs.dep.ok(fs, M1)) -> H.funcs.dep.ok(fs, M2):
  match fs:
    case Nil{}: Unit{}
    case Con{Cr.Cir.Func{_, _, +body, _, _}, rest}:
      (h1, hr) = h
      (N.le_trans(T.dep(body), U32.to_nat(M1), U32.to_nat(M2), h1, hM), u.fdep.mono(rest, M1, M2, hM, hr))

def u.fdep.app(a: List<&2, Cr.Cir.Func>, +b: List<&2, Cr.Cir.Func>, +MD: U32,
  ha: H.funcs.dep.ok(a, MD), hb: H.funcs.dep.ok(b, MD)) -> H.funcs.dep.ok(List.append(&2, Cr.Cir.Func, a, b), MD):
  match a:
    case Nil{}: hb
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      (h1, hr) = ha
      (h1, u.fdep.app(rest, b, MD, hr, hb))

def u.fdep.app.l(a: List<&2, Cr.Cir.Func>, +b: List<&2, Cr.Cir.Func>, +MD: U32,
  h: H.funcs.dep.ok(List.append(&2, Cr.Cir.Func, a, b), MD)) -> H.funcs.dep.ok(a, MD):
  match a:
    case Nil{}: Unit{}
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      (h1, hr) = h
      (h1, u.fdep.app.l(rest, b, MD, hr))

def u.fdep.app.r(a: List<&2, Cr.Cir.Func>, +b: List<&2, Cr.Cir.Func>, +MD: U32, h: H.funcs.dep.ok(List.append(&2, Cr.Cir.Func, a, b), MD)) -> H.funcs.dep.ok(b, MD):
  match a:
    case Nil{}: h
    case Con{Cr.Cir.Func{_, _, _, _, _}, rest}:
      (_, hr) = h
      u.fdep.app.r(rest, b, MD, hr)

def u.val_4096() -> {U32.to_nat(4096) == N.D(12n, 1n) : Nat}:
  %Equal.sym(U32, 4096, U32{N.bit(32n, 12n)}, {==}) : {U32.to_nat(_) == N.D(12n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 12n)}), Word.to_nat(32n, N.bit(32n, 12n)), N.u32_to_nat(N.bit(32n, 12n))) :
    {_ == N.D(12n, 1n) : Nat}
  N.bit_val(32n, 12n, Unit{})

def u.le_4096_MD(+u: Nat, +eu: {1n == u : Nat}, +MD: U32, +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat}) ->
  N.Le(U32.to_nat(4096), U32.to_nat(MD)):
  +e1 : {U32.to_nat(4096) == N.D(12n, u) : Nat} =
    %eu : {U32.to_nat(4096) == N.D(12n, _) : Nat}
    u.val_4096()
  N.le_rw_l(N.D(12n, u), U32.to_nat(4096), U32.to_nat(MD), Equal.sym(Nat, U32.to_nat(4096), N.D(12n, u), e1),
    N.le_trans(N.D(12n, u), N.D(31n, u), U32.to_nat(MD), CV.d_le_d(u, 12n, 31n, 19n, {==}),
      CV.le_pow_u(31n, U32.to_nat(MD), u, eu, vMD)))

def u.rem.dispatch_cases(+R: Nat, fs: List<&2, Cg.Cg.Compiled>, +idx: U32) ->
  u.RemLeList(R, Cg.Cg.dispatch_cases(fs, idx)):
  match fs:
    case Nil{}: Unit{}
    case Con{Cg.Cg.Compiled{_, _}, rest}: (Unit{}, u.rem.dispatch_cases(R, rest, U32.inc(idx)))

def u.fdep.dispatch(+u: Nat, +eu: {1n == u : Nat}, +MD: U32, +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  fs: List<&2, Cg.Cg.Compiled>, +hlen: N.Le(List.length(&2, Cg.Cg.Compiled, fs), N.D(13n, u))) ->
  H.funcs.dep.ok([Cg.Cg.make_dispatch(fs)], MD):
  match fs:
    case Nil{}:
      u.fdep.mono([Mc.Fn.cg_dispatch.empty()], 4096, MD, u.le_4096_MD(u, eu, MD, vMD),
        u.fdep.app.r(Mc.Mach.funcs.core(), [Mc.Fn.cg_dispatch.empty()], 4096, H.mach.hfd()))
    case Con{+c, +rest}:
      +fs1 : List<&2, Cg.Cg.Compiled> = Con{c, rest}
      +m = List.length(&2, Cg.Cg.Compiled, fs1)
      +cs = Cg.Cg.dispatch_cases(fs1, 8)
      +body = Mc.M.switch(Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), cs, Mc.M.set(5n, Mc.M.c(4)))
      +hcs_len : N.Le(List.length(&2, Cr.Cir.Stmt, cs), N.D(13n, u)) =
        N.le_rw_l(m, List.length(&2, Cr.Cir.Stmt, cs), N.D(13n, u),
          Equal.sym(Nat, List.length(&2, Cr.Cir.Stmt, cs), m, CSz.dispatch.cases.len(fs1, 8)), hlen)
      +hrem : u.RemLe(N.D(13n, u), body) =
        u.rem.switch(N.D(13n, u), Mc.M.sub(Mc.M.g(0n), Mc.M.c(1)), cs, Mc.M.set(5n, Mc.M.c(4)),
          hcs_len, u.rem.dispatch_cases(N.D(13n, u), fs1, 8), Unit{})
      +h4 : N.Le(4n, N.D(14n, u)) = CV.le_small_d(u, eu, 4n, 14n, 11n, Unit{}, {==})
      +hR : N.Le(1n+N.D(13n, u), N.D(14n, u)) =
        N.le_rw_r(1n+N.D(13n, u), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), CV.d_plus_d(u, 13n),
          N.add_mono(1n, N.D(13n, u), N.D(13n, u), N.D(13n, u), CV.le_small_d(u, eu, 1n, 13n, 10n, Unit{}, {==}), N.le_refl(N.D(13n, u))))
      +hd1 : N.Le(T.dep(body), u.scale(CS.NS(body), N.D(14n, u))) =
        u.rem.dep(N.D(14n, u), N.D(13n, u), body, h4, hR, hrem)
      +hns_nf : N.Le(CS.NS(body), CS.NF(Cg.Cg.make_dispatch(fs1))) =
        N.le_trans(CS.NS(body), Nat.add(CS.NS(body), 2n), 1n+Nat.add(CS.NS(body), 2n),
          N.le_add_r(CS.NS(body), 2n), N.le_add_l(1n, Nat.add(CS.NS(body), 2n)))
      +hns_12 : N.Le(CS.NS(body), 20n+Nat.mul(m, 12n)) =
        N.le_trans(CS.NS(body), CS.NF(Cg.Cg.make_dispatch(fs1)), 20n+Nat.mul(m, 12n), hns_nf, CSz.make_dispatch.nf.le(fs1))
      +h20 : N.Le(20n, N.D(15n, u)) =
        N.le_trans(20n, N.D(5n, u), N.D(15n, u), (%eu : N.Le(20n, N.D(5n, _)); Unit{}), CV.d_le_d(u, 5n, 15n, 10n, {==}))
      +hd3 : N.Le(N.D(3n, m), N.D(16n, u)) =
        N.le_rw_r(N.D(3n, m), N.D(3n, N.D(13n, u)), N.D(16n, u), N.D_add(3n, 13n, 16n, u, {==}), M.D_mono(3n, m, N.D(13n, u), hlen))
      +hd2 : N.Le(N.D(2n, m), N.D(15n, u)) =
        N.le_rw_r(N.D(2n, m), N.D(2n, N.D(13n, u)), N.D(15n, u), N.D_add(2n, 13n, 15n, u, {==}), M.D_mono(2n, m, N.D(13n, u), hlen))
      +hsum17 : N.Le(20n+Nat.mul(m, 12n), N.D(17n, u)) =
        N.le_trans(20n+Nat.mul(m, 12n), Nat.add(N.D(15n, u), Nat.add(N.D(16n, u), N.D(15n, u))), N.D(17n, u),
          N.add_mono(20n, N.D(15n, u), Nat.mul(m, 12n), Nat.add(N.D(16n, u), N.D(15n, u)), h20,
            N.le_trans(Nat.mul(m, 12n), Nat.add(N.D(3n, m), N.D(2n, m)), Nat.add(N.D(16n, u), N.D(15n, u)),
              u.mul12.le(m), N.add_mono(N.D(3n, m), N.D(16n, u), N.D(2n, m), N.D(15n, u), hd3, hd2))),
          N.le_rw_l(Nat.add(N.D(16n, u), Nat.add(N.D(15n, u), N.D(15n, u))), Nat.add(N.D(15n, u), Nat.add(N.D(16n, u), N.D(15n, u))), N.D(17n, u),
            Equal.trans(Nat, Nat.add(N.D(16n, u), Nat.add(N.D(15n, u), N.D(15n, u))),
              Nat.add(Nat.add(N.D(16n, u), N.D(15n, u)), N.D(15n, u)),
              Nat.add(N.D(15n, u), Nat.add(N.D(16n, u), N.D(15n, u))),
              Equal.sym(Nat, Nat.add(Nat.add(N.D(16n, u), N.D(15n, u)), N.D(15n, u)), Nat.add(N.D(16n, u), Nat.add(N.D(15n, u), N.D(15n, u))),
                Z.add.assoc(N.D(16n, u), N.D(15n, u), N.D(15n, u))),
              Equal.trans(Nat, Nat.add(Nat.add(N.D(16n, u), N.D(15n, u)), N.D(15n, u)),
                Nat.add(Nat.add(N.D(15n, u), N.D(16n, u)), N.D(15n, u)),
                Nat.add(N.D(15n, u), Nat.add(N.D(16n, u), N.D(15n, u))),
                Equal.cong(Nat, Nat, v => Nat.add(v, N.D(15n, u)), Nat.add(N.D(16n, u), N.D(15n, u)),
                  Nat.add(N.D(15n, u), N.D(16n, u)), Z.add.comm(N.D(16n, u), N.D(15n, u))),
                Z.add.assoc(N.D(15n, u), N.D(16n, u), N.D(15n, u)))),
            N.le_rw_l(N.D(17n, u), Nat.add(N.D(16n, u), Nat.add(N.D(15n, u), N.D(15n, u))), N.D(17n, u),
              Equal.sym(Nat, Nat.add(N.D(16n, u), Nat.add(N.D(15n, u), N.D(15n, u))), N.D(17n, u),
                Equal.trans(Nat, Nat.add(N.D(16n, u), Nat.add(N.D(15n, u), N.D(15n, u))),
                  Nat.add(N.D(16n, u), N.D(16n, u)), N.D(17n, u),
                  Equal.cong(Nat, Nat, v => Nat.add(N.D(16n, u), v), Nat.add(N.D(15n, u), N.D(15n, u)),
                    N.D(16n, u), CV.d_plus_d(u, 15n)),
                  CV.d_plus_d(u, 16n))), N.le_refl(N.D(17n, u)))))
      +hns17 : N.Le(CS.NS(body), N.D(17n, u)) = N.le_trans(CS.NS(body), 20n+Nat.mul(m, 12n), N.D(17n, u), hns_12, hsum17)
      +hd31 : N.Le(T.dep(body), N.D(31n, u)) =
        N.le_rw_r(T.dep(body), u.scale(N.D(17n, u), N.D(14n, u)), N.D(31n, u), u.scale.d2(17n, 14n, u, eu),
          N.le_trans(T.dep(body), u.scale(CS.NS(body), N.D(14n, u)), u.scale(N.D(17n, u), N.D(14n, u)),
            hd1, u.scale.mono(CS.NS(body), N.D(17n, u), N.D(14n, u), hns17)))
      (N.le_trans(T.dep(body), N.D(31n, u), U32.to_nat(MD), hd31, CV.le_pow_u(31n, U32.to_nat(MD), u, eu, vMD)), Unit{})

def u.fdep.extract(+u: Nat, +eu: {1n == u : Nat}, +MD: U32, +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  fs: List<&2, Cg.Cg.Compiled>, hrem: u.RemFuncs(252n, fs),
  +hns: N.Le(CS.NFs(Cg.Cg.extract_funcs(fs)), N.D(20n, u))) ->
  H.funcs.dep.ok(Cg.Cg.extract_funcs(fs), MD):
  match fs:
    case Nil{}: Unit{}
    case Con{Cg.Cg.Compiled{Cr.Cir.Func{_, _, +body, +ret, _}, _}, +rest}:
      (hr1, hrr) = hrem
      +h4 : N.Le(4n, N.D(8n, u)) = (%eu : N.Le(4n, N.D(8n, _)); Unit{})
      +hR : N.Le(253n, N.D(8n, u)) = (%eu : N.Le(253n, N.D(8n, _)); Unit{})
      +hd1 : N.Le(T.dep(body), u.scale(CS.NS(body), N.D(8n, u))) = u.rem.dep(N.D(8n, u), 252n, body, h4, hR, hr1)
      +hb20 : N.Le(CS.NS(body), N.D(20n, u)) =
        N.le_trans(CS.NS(body), 1n+Nat.add(CS.NS(body), CS.NEs(ret)), N.D(20n, u),
          N.le_trans(CS.NS(body), Nat.add(CS.NS(body), CS.NEs(ret)), 1n+Nat.add(CS.NS(body), CS.NEs(ret)),
            N.le_add_r(CS.NS(body), CS.NEs(ret)), N.le_add_l(1n, Nat.add(CS.NS(body), CS.NEs(ret)))),
          N.le_trans(1n+Nat.add(CS.NS(body), CS.NEs(ret)),
            Nat.add(1n+Nat.add(CS.NS(body), CS.NEs(ret)), CS.NFs(Cg.Cg.extract_funcs(rest))), N.D(20n, u),
            N.le_add_r(1n+Nat.add(CS.NS(body), CS.NEs(ret)), CS.NFs(Cg.Cg.extract_funcs(rest))), hns))
      +hd28 : N.Le(T.dep(body), N.D(28n, u)) =
        N.le_rw_r(T.dep(body), u.scale(N.D(20n, u), N.D(8n, u)), N.D(28n, u), u.scale.d2(20n, 8n, u, eu),
          N.le_trans(T.dep(body), u.scale(CS.NS(body), N.D(8n, u)), u.scale(N.D(20n, u), N.D(8n, u)),
            hd1, u.scale.mono(CS.NS(body), N.D(20n, u), N.D(8n, u), hb20)))
      +hdM : N.Le(T.dep(body), U32.to_nat(MD)) =
        N.le_trans(T.dep(body), N.D(31n, u), U32.to_nat(MD),
          N.le_trans(T.dep(body), N.D(28n, u), N.D(31n, u), hd28, CV.d_le_d(u, 28n, 31n, 3n, {==})),
          CV.le_pow_u(31n, U32.to_nat(MD), u, eu, vMD))
      +hnsr : N.Le(CS.NFs(Cg.Cg.extract_funcs(rest)), N.D(20n, u)) =
        N.le_trans(CS.NFs(Cg.Cg.extract_funcs(rest)),
          Nat.add(1n+Nat.add(CS.NS(body), CS.NEs(ret)), CS.NFs(Cg.Cg.extract_funcs(rest))), N.D(20n, u),
          N.le_add_l(1n+Nat.add(CS.NS(body), CS.NEs(ret)), CS.NFs(Cg.Cg.extract_funcs(rest))), hns)
      (hdM, u.fdep.extract(u, eu, MD, vMD, rest, hrr, hnsr))

def u.fdep.done(+u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +ds: List<&2, Bk.Def>, +es: List<&2, Mc.Img.Def>, +ids: Mc.Img.Trie, +refs: Mc.Img.Trie,
  res: Cg.Cg.LoopAcc, hrem: u.RemAcc(252n, res),
  +hN: N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, res)))), N.D(20n, 1n)),
  +hlen: N.Le(List.length(&2, Cr.Cir.Func, CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, res))), 8n+U32.to_nat(L))) ->
  H.funcs.dep.ok(CgS.Result.funcs(Cg.Cg.compile.done(ds, es, ids, refs, res)), MD):
  match res:
    case Cg.Cg.LoopAcc{_, _, _, _, _, +rev_fs}:
      +eu = CV.big_ok.u(u, T10, L, E, S16, hb)
      +hL = CV.le_L_d13(u, T10, L, E, S16, hb)
      +fs = List.reverse(&2, Cg.Cg.Compiled, rev_fs)
      +ext = Cg.Cg.extract_funcs(fs)
      +tail : List<&2, Cr.Cir.Func> = Con{Cg.Cg.make_dispatch(fs), ext}
      +all_fs = List.append(&2, Cr.Cir.Func, Mc.Mach.funcs.core(), tail)
      +hcore : H.funcs.dep.ok(Mc.Mach.funcs.core(), MD) =
        u.fdep.mono(Mc.Mach.funcs.core(), 4096, MD, u.le_4096_MD(u, eu, MD, vMD),
          u.fdep.app.l(Mc.Mach.funcs.core(), [Mc.Fn.cg_dispatch.empty()], 4096, H.mach.hfd()))
      +elen : {List.length(&2, Cr.Cir.Func, all_fs) == 8n+List.length(&2, Cg.Cg.Compiled, fs) : Nat} =
        Equal.trans(Nat, List.length(&2, Cr.Cir.Func, all_fs), 7n+List.length(&2, Cr.Cir.Func, tail), 8n+List.length(&2, Cg.Cg.Compiled, fs),
          CV.list.len_app(Cr.Cir.Func, Mc.Mach.funcs.core(), tail),
          Equal.cong(Nat, Nat, v => 8n+v, List.length(&2, Cr.Cir.Func, ext), List.length(&2, Cg.Cg.Compiled, fs), CSz.extract.len(fs)))
      +hfs_lenL : N.Le(List.length(&2, Cg.Cg.Compiled, fs), U32.to_nat(L)) =
        N.le_rw_l(List.length(&2, Cr.Cir.Func, all_fs), 8n+List.length(&2, Cg.Cg.Compiled, fs), 8n+U32.to_nat(L), elen, hlen)
      +hfs_13 : N.Le(List.length(&2, Cg.Cg.Compiled, fs), N.D(13n, u)) =
        N.le_trans(List.length(&2, Cg.Cg.Compiled, fs), U32.to_nat(L), N.D(13n, u), hfs_lenL, hL)
      +hdisp : H.funcs.dep.ok([Cg.Cg.make_dispatch(fs)], MD) = u.fdep.dispatch(u, eu, MD, vMD, fs, hfs_13)
      +hNu : N.Le(CS.NFs(all_fs), N.D(20n, u)) =
        %eu : N.Le(CS.NFs(all_fs), N.D(20n, _))
        N.le_trans(CS.NFs(all_fs), Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(all_fs)), N.D(20n, 1n),
          N.le_add_l(CS.NS(Mc.Mach.code()), CS.NFs(all_fs)), hN)
      +hext_ns : N.Le(CS.NFs(ext), N.D(20n, u)) =
        N.le_trans(CS.NFs(ext), CS.NFs(tail), N.D(20n, u),
          N.le_add_l(CS.NF(Cg.Cg.make_dispatch(fs)), CS.NFs(ext)),
          N.le_trans(CS.NFs(tail), Nat.add(CS.NFs(Mc.Mach.funcs.core()), CS.NFs(tail)), N.D(20n, u),
            N.le_add_l(CS.NFs(Mc.Mach.funcs.core()), CS.NFs(tail)),
            N.le_rw_l(CS.NFs(all_fs), Nat.add(CS.NFs(Mc.Mach.funcs.core()), CS.NFs(tail)), N.D(20n, u),
              CSz.nfs.app(Mc.Mach.funcs.core(), tail), hNu)))
      +hext : H.funcs.dep.ok(ext, MD) =
        u.fdep.extract(u, eu, MD, vMD, fs, u.rem.rev_go(252n, rev_fs, Nil{}, hrem, Unit{}), hext_ns)
      u.fdep.app(Mc.Mach.funcs.core(), tail, MD, hcore, u.fdep.app([Cg.Cg.make_dispatch(fs)], ext, MD, hdisp, hext))

def u.fregs.of_le(fs: List<&2, Cr.Cir.Func>, +T10: U32, +S16: U32,
  +h8: N.Le(8n+U32.to_nat(T10), U32.to_nat(S16)), h: V.funcs.le(fs, T10)) -> H.funcs.regs.ok(fs, S16):
  match fs:
    case Nil{}: Unit{}
    case Con{Cr.Cir.Func{_, +r, _, _, _}, rest}:
      (h1, hr) = h
      (N.le_trans(8n+r, 8n+U32.to_nat(T10), U32.to_nat(S16), h1, h8), u.fregs.of_le(rest, T10, S16, h8, hr))

def u.cg.mod.eq(r: Cg.Cg.Result) ->
  {C.Compiler.module.cg(r) == C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)) : List<&2, Word(8n)>}:
  match r:
    case Cg.Cg.Result{_, _}: {==}

# Symbolic bundle of all Layer A hypotheses for Cg.compile(ds)
def u.CgBundle(+ds: List<&2, Bk.Def>, +S16: U32, +MD: U32) -> Data:
  +funcs = CgS.Result.funcs(Cg.Cg.compile(ds))
  +cells = CgS.Result.cells(Cg.Cg.compile(ds))
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  Sigma<&2, &2, {V.ok.stmt.with(funcs, Mc.Mach.code(), Mc.Mach.regs()) == True{} : Bool}, _ =>
  Sigma<&2, &2, {V.ok.funcs(funcs, funcs) == True{} : Bool}, _ =>
  Sigma<&2, &2, CS.OomsOk(funcs), _ =>
  Sigma<&2, &2, T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), funcs, k), funcs, S16, MD), _ =>
  Sigma<&2, &2, N.Le(8n+Mc.Mach.regs(), U32.to_nat(S16)), _ =>
  Sigma<&2, &2, V.funcs.le(funcs, S16), _ =>
  Sigma<&2, &2, N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(S16)), _ =>
  Sigma<&2, &2, N.Le(T.dep(Mc.Mach.code()), U32.to_nat(MD)), _ =>
    N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(funcs)), N.D(20n, 1n))>>>>>>>>

def u.cg.bundle.of(
  +ds: List<&2, Bk.Def>, +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  hco: CV.CompileOk(T10, L, CgS.Result.funcs(Cg.Cg.compile(ds))),
  hsz: Sigma<&2, &2,
    N.Le(Nat.add(CS.NS(Mc.Mach.code()), CS.NFs(CgS.Result.funcs(Cg.Cg.compile(ds)))), N.D(20n, 1n)), _ =>
    Sigma<&2, &2, CS.OomsOk(CgS.Result.funcs(Cg.Cg.compile(ds))), _ =>
      N.Le(List.length(&2, Cr.Cir.Func, CgS.Result.funcs(Cg.Cg.compile(ds))), 8n+U32.to_nat(L))>>
) -> u.CgBundle(ds, S16, MD):
  (+hokp, (+hokf, (+hlen, (+hfT10, _)))) = hco
  (+hN, (+hooms, _)) = hsz
  +eu = CV.big_ok.u(u, T10, L, E, S16, hb)
  +vT10 = CV.big_ok.vT10(u, T10, L, E, S16, hb)
  +vS16 = CV.big_ok.vS16(u, T10, L, E, S16, hb)
  +hL = CV.le_L_d13(u, T10, L, E, S16, hb)
  +funcs = CgS.Result.funcs(Cg.Cg.compile(ds))
  +cells = CgS.Result.cells(Cg.Cg.compile(ds))
  +hT10_S16 : N.Le(U32.to_nat(T10), U32.to_nat(S16)) =
    N.le_rw_l(N.D(10n, u), U32.to_nat(T10), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(T10), N.D(10n, u), vT10),
      N.le_rw_r(N.D(10n, u), N.D(16n, u), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
        CV.d_le_d(u, 10n, 16n, 6n, {==})))
  +h8T10_S16 : N.Le(8n+U32.to_nat(T10), U32.to_nat(S16)) =
    N.le_rw_l(8n+N.D(10n, u), 8n+U32.to_nat(T10), U32.to_nat(S16),
      Equal.cong(Nat, Nat, v => 8n+v, N.D(10n, u), U32.to_nat(T10), Equal.sym(Nat, U32.to_nat(T10), N.D(10n, u), vT10)),
      N.le_rw_r(8n+N.D(10n, u), N.D(16n, u), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
        N.le_trans(8n+N.D(10n, u), N.D(11n, u), N.D(16n, u),
          N.le_rw_r(8n+N.D(10n, u), Nat.add(N.D(10n, u), N.D(10n, u)), N.D(11n, u), CV.d_plus_d(u, 10n),
            N.add_mono(8n, N.D(10n, u), N.D(10n, u), N.D(10n, u), CV.le_small_d(u, eu, 8n, 10n, 7n, Unit{}, {==}), N.le_refl(N.D(10n, u)))),
          CV.d_le_d(u, 11n, 16n, 5n, {==}))))
  +hR : N.Le(8n+Mc.Mach.regs(), U32.to_nat(S16)) =
    N.le_trans(8n+Mc.Mach.regs(), N.D(10n, u), U32.to_nat(S16), CV.le_mach_d10(u, eu),
      N.le_rw_r(N.D(10n, u), N.D(16n, u), U32.to_nat(S16), Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
        CV.d_le_d(u, 10n, 16n, 6n, {==})))
  +hfl : V.funcs.le(funcs, S16) = V.funcs.le.mono(funcs, T10, S16, hT10_S16, hfT10)
  +hfr : H.funcs.regs.ok(funcs, S16) = u.fregs.of_le(funcs, T10, S16, h8T10_S16, hfT10)
  +hlen_d14 : N.Le(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u)) =
    N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+N.D(13n, u), N.D(14n, u),
      N.le_trans(List.length(&2, Cr.Cir.Func, funcs), 8n+U32.to_nat(L), 8n+N.D(13n, u), hlen,
        N.add_mono(8n, 8n, U32.to_nat(L), N.D(13n, u), N.le_refl(8n), hL)),
      N.le_rw_r(8n+N.D(13n, u), Nat.add(N.D(13n, u), N.D(13n, u)), N.D(14n, u), CV.d_plus_d(u, 13n),
        N.add_mono(8n, N.D(13n, u), N.D(13n, u), N.D(13n, u), CV.le_small_d(u, eu, 8n, 13n, 10n, Unit{}, {==}), N.le_refl(N.D(13n, u)))))
  +hfn : N.Le(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), U32.to_nat(S16)) =
    N.le_rw_r(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), N.D(16n, u), U32.to_nat(S16),
      Equal.sym(Nat, U32.to_nat(S16), N.D(16n, u), vS16),
      N.le_rw_r(5n+Nat.double(List.length(&2, Cr.Cir.Func, funcs)), Nat.add(N.D(15n, u), N.D(15n, u)), N.D(16n, u), CV.d_plus_d(u, 15n),
        N.add_mono(5n, N.D(15n, u), Nat.double(List.length(&2, Cr.Cir.Func, funcs)), N.D(15n, u),
          CV.le_small_d(u, eu, 5n, 15n, 12n, Unit{}, {==}),
          N.double_mono(List.length(&2, Cr.Cir.Func, funcs), N.D(14n, u), hlen_d14))))
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +refs = Mc.Img.refs(es, Mc.Img.Trie.none{})
  +rc = Cg.Cg.ref_scan.defs(ds, es, Mc.Img.Trie.none{})
  +prims = Mc.Img.prims(ds, refs)
  +consts = Cg.Cg.consts.go(ds, es, Mc.Img.Trie.none{})
  +acc0 : Cg.Cg.LoopAcc = Cg.Cg.LoopAcc{1, 524288, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, prims, Nil{}}
  +res = Cg.Cg.compile_defs(ds, es, ids, refs, rc, consts, acc0)
  +hrem : u.RemAcc(252n, res) = u.rem.compile_defs(252n, Unit{}, Unit{}, ds, es, ids, refs, rc, consts, acc0, Unit{})
  +hfd : H.funcs.dep.ok(funcs, MD) = u.fdep.done(u, T10, L, E, S16, MD, hb, vMD, ds, es, ids, refs, res, hrem, hN, hlen)
  +hFS : T.FuncsOK(M.mod.with.ts(funcs), M.mod.with.fs(Mc.Mach.code(), Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), funcs, S16, MD) =
    H.funcs.ok.build(Mc.Mach.code(), Mc.Mach.regs(), funcs, Cr.Wasm.encode.len(Cr.Cir.Cell, cells), S16, MD, hokf, hfr, hfd, hfn)
  +hd : N.Le(T.dep(Mc.Mach.code()), U32.to_nat(MD)) =
    N.le_trans(T.dep(Mc.Mach.code()), U32.to_nat(4096), U32.to_nat(MD), H.mach.hd(), u.le_4096_MD(u, eu, MD, vMD))
  (hokp, (hokf, (hooms, (hFS, (hR, (hfl, (hfn, (hd, hN))))))))

def u.cg.bundle.sym(
  +ds: List<&2, Bk.Def>, +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32, +B: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +eB: {B == 524288 : U32}, +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat}, +h0L: {U32.is_lt(0, L) == True{} : Bool}
) -> u.CgBundle(ds, S16, MD):
  +eL = CV.big_ok.eL(u, T10, L, E, S16, hb)
  u.cg.bundle.of(ds, u, T10, L, E, S16, MD, hb, vMD,
    CV.compile.ok.sym(ds, u, T10, L, E, S16, hb),
    CSz.cg.size.all.sym(ds, B, L, eB, eL, vB, h0L))

# Closed 1-arg Cir result wrapper (matching Compiler/proof.bend so typechecking
# never unfolds Mach.code or duplicates Cg.compile(ds))
def cg.result.of(r: Cg.Cg.Result) -> Nat -> List<&2, Word(8n)> -> U32 -> Wa.Wasm.Outcome:
  match r:
    case Cg.Cg.Result{funcs, cells}:
      n => i => m => Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), funcs, cells, i, m)

def cg.result(+n: Nat, r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32) -> Wa.Wasm.Outcome:
  cg.result.of(r)(n, i, m)

def u.cg.result.eq(+n: Nat, r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32) ->
  {cg.result(n, r, i, m) == Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r), i, m) : Wa.Wasm.Outcome}:
  match r:
    case Cg.Cg.Result{_, _}: {==}

def u.cg.safe.to(+r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32,
  safe: @+n:Nat -> {cg.result(n, r, i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}) ->
  @+n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  +n => et => safe(n)(
    (%Equal.sym(Wa.Wasm.Outcome, cg.result(n, r, i, m), Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r), i, m), u.cg.result.eq(n, r, i, m)) :
      {_ == Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}; et))

def u.cg.sound.from(+r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &n:Nat -> {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &n:Nat -> {cg.result(n, r, i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+n, en) = s
  (n, (%Equal.sym(Wa.Wasm.Outcome, cg.result(n, r, i, m), Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r), i, m), u.cg.result.eq(n, r, i, m)) :
    {_ == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; en))

# The 5 symbolic and concrete Codegen Layer A laws (matching Compiler/proof.bend)
def cg_wasm.sound.of(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  +S16: U32, +MD: U32, bun: u.CgBundle(ds, S16, MD),
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+hokp, (_, (_, (+hFS, (+hR, (_, (_, (+hd, _)))))))) = bun
  +e1 = {(%u.cg.mod.eq(Cg.Cg.compile(ds)) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e) :
    {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds))), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}
  u.cg.sound.from(Cg.Cg.compile(ds), i, m, o,
    prog_wasm.sound(f, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)),
      i, m, gs, o, S16, MD, CgP.cg.img.small(p, ds, rd, small), hokp, hFS, hR, hd, CR.cg.round(p, ds, rd, small), CV.cg.valid.module(ds),
      u.cg.safe.to(Cg.Cg.compile(ds), i, m, safe), e1))

def cg_wasm.sound.sym(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32, +B: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +eB: {B == 524288 : U32}, +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat}, +h0L: {U32.is_lt(0, L) == True{} : Bool},
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  cg_wasm.sound.of(f, p, ds, i, m, gs, o, S16, MD, u.cg.bundle.sym(ds, u, T10, L, E, S16, MD, B, hb, vMD, eB, vB, h0L), rd, small, safe, e)

def cg_wasm.sound(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome},
  e: {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  cg_wasm.sound.sym(f, p, ds, i, m, gs, o, 1n, 1024, 8000, 8192, 65536, 4294967295, 524288,
    ({==}, ({==}, (CV.val_1024(), ({==}, ({==}, (CV.val_8192(), N.val_65536())))))),
    M.val_MAX(), {==}, CSz.val_B(), {==}, rd, small, safe, e)

def u.cg.or.rw(+f: Nat, +r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +o: List<&2, Word(8n)>,
  c: Or({Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
        {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  Or({Wa.Wasm.run(f, C.Compiler.module.cg(r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
     {Wa.Wasm.run(f, C.Compiler.module.cg(r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  match c:
    case Inl{a}:
      Inl{(%Equal.sym(List<&2, Word(8n)>, C.Compiler.module.cg(r), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), u.cg.mod.eq(r)) :
        {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; a)}
    case Inr{b}:
      Inr{(%Equal.sym(List<&2, Word(8n)>, C.Compiler.module.cg(r), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), u.cg.mod.eq(r)) :
        {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; b)}

def u.cg.result.rw(+r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome})) ->
  &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.cg(r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
    {Wa.Wasm.run(f, C.Compiler.module.cg(r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+f, q) = s
  (f, gs => u.cg.or.rw(f, r, i, m, gs, o, q(gs)))

def cg_wasm.result.of(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +S16: U32, +MD: U32, bun: u.CgBundle(ds, S16, MD),
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  (+hokp, (+hokf, (+hooms, (+hFS, (+hR, (+hfl, (+hfn, (+hd, +hN)))))))) = bun
  e1 = {(%u.cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e) :
    {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}
  u.cg.result.rw(Cg.Cg.compile(ds), i, m, o,
    prog_wasm.result(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)),
      i, m, o, S16, MD, CgP.cg.img.small(p, ds, rd, small), hokp, hokf, hooms, hFS, hR, hfl, hfn, hd, hN,
      CR.cg.round(p, ds, rd, small), CV.cg.valid.module(ds), e1))

def cg_wasm.result.sym(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32, +B: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +eB: {B == 524288 : U32}, +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat}, +h0L: {U32.is_lt(0, L) == True{} : Bool},
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  cg_wasm.result.of(n, p, ds, i, m, o, S16, MD, u.cg.bundle.sym(ds, u, T10, L, E, S16, MD, B, hb, vMD, eB, vB, h0L), rd, small, e)

def cg_wasm.result(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> Or({Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome},
  {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}):
  cg_wasm.result.sym(n, p, ds, i, m, o, 1n, 1024, 8000, 8192, 65536, 4294967295, 524288,
    ({==}, ({==}, (CV.val_1024(), ({==}, ({==}, (CV.val_8192(), N.val_65536())))))),
    M.val_MAX(), {==}, CSz.val_B(), {==}, rd, small, e)

def u.cg.oom.rw(+r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32,
  s: &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}) ->
  &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.cg(r), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  (+f, q) = s
  (f, gs =>
    %Equal.sym(List<&2, Word(8n)>, C.Compiler.module.cg(r), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), u.cg.mod.eq(r)) :
      {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
    q(gs))

def cg_wasm.oom.of(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32,
  +S16: U32, +MD: U32, bun: u.CgBundle(ds, S16, MD),
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  (+hokp, (+hokf, (+hooms, (+hFS, (+hR, (+hfl, (+hfn, (+hd, +hN)))))))) = bun
  e1 = {(%u.cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}; e) :
    {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}}
  u.cg.oom.rw(Cg.Cg.compile(ds), i, m,
    prog_wasm.oom(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)),
      i, m, S16, MD, CgP.cg.img.small(p, ds, rd, small), hokp, hokf, hooms, hFS, hR, hfl, hfn, hd, hN,
      CR.cg.round(p, ds, rd, small), CV.cg.valid.module(ds), e1))

def cg_wasm.oom.sym(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32, +B: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +eB: {B == 524288 : U32}, +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat}, +h0L: {U32.is_lt(0, L) == True{} : Bool},
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  cg_wasm.oom.of(n, p, ds, i, m, S16, MD, u.cg.bundle.sym(ds, u, T10, L, E, S16, MD, B, hb, vMD, eB, vB, h0L), rd, small, e)

def cg_wasm.oom(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}
) -> &f:Nat -> @+gs:List<&2, Bool> -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome}:
  cg_wasm.oom.sym(n, p, ds, i, m, 1n, 1024, 8000, 8192, 65536, 4294967295, 524288,
    ({==}, ({==}, (CV.val_1024(), ({==}, ({==}, (CV.val_8192(), N.val_65536())))))),
    M.val_MAX(), {==}, CSz.val_B(), {==}, rd, small, e)

def u.cg.result_all.rw(+r: Cg.Cg.Result, +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  s: &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}) ->
  &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.cg(r), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+f, q) = s
  (f, (%Equal.sym(List<&2, Word(8n)>, C.Compiler.module.cg(r), C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(r), CgS.Result.cells(r)), u.cg.mod.eq(r)) :
    {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; q))

def cg_wasm.result.all.of(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +S16: U32, +MD: U32, bun: u.CgBundle(ds, S16, MD),
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  (+hokp, (_, (_, (+hFS, (+hR, (_, (_, (+hd, _)))))))) = bun
  e1 = {(%u.cg.result.eq(n, Cg.Cg.compile(ds), i, m) : {_ == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}; e) :
    {Cr.Cir.result.with(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}}
  u.cg.result_all.rw(Cg.Cg.compile(ds), i, m, o,
    prog_wasm.result.all(n, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)),
      i, m, o, S16, MD, CgP.cg.img.small(p, ds, rd, small), hokp, hFS, hR, hd, CR.cg.round(p, ds, rd, small), CV.cg.valid.module(ds), e1))

def cg_wasm.result.all.sym(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32, +B: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +eB: {B == 524288 : U32}, +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat}, +h0L: {U32.is_lt(0, L) == True{} : Bool},
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  cg_wasm.result.all.of(n, p, ds, i, m, o, S16, MD, u.cg.bundle.sym(ds, u, T10, L, E, S16, MD, B, hb, vMD, eB, vB, h0L), rd, small, e)

def cg_wasm.result.all(
  +n: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +o: List<&2, Word(8n)>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  e: {cg.result(n, Cg.Cg.compile(ds), i, m) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> &f:Nat -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, []}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}:
  cg_wasm.result.all.sym(n, p, ds, i, m, o, 1n, 1024, 8000, 8192, 65536, 4294967295, 524288,
    ({==}, ({==}, (CV.val_1024(), ({==}, ({==}, (CV.val_8192(), N.val_65536())))))),
    M.val_MAX(), {==}, CSz.val_B(), {==}, rd, small, e)

def cg_wasm.in_subset.of(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +S16: U32, +MD: U32, bun: u.CgBundle(ds, S16, MD),
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  (+hokp, (_, (_, (+hFS, (+hR, (_, (_, (+hd, _)))))))) = bun
  e =>
    +e1 = {(%u.cg.mod.eq(Cg.Cg.compile(ds)) : {Wa.Wasm.run(f, _, i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}; e) :
      {Wa.Wasm.run(f, C.Compiler.module.of(Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds))), i, Wa.Wasm.Engine{m, gs}) == Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}}
    prog_wasm.in_subset(f, Mc.Mach.code(), Mc.Mach.regs(), CgS.Result.funcs(Cg.Cg.compile(ds)), CgS.Result.cells(Cg.Cg.compile(ds)),
      i, m, gs, S16, MD, CgP.cg.img.small(p, ds, rd, small), hokp, hFS, hR, hd, CR.cg.round(p, ds, rd, small), CV.cg.valid.module(ds),
      u.cg.safe.to(Cg.Cg.compile(ds), i, m, safe), e1)

def cg_wasm.in_subset.sym(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +u: Nat, +T10: U32, +L: U32, +E: U32, +S16: U32, +MD: U32, +B: U32,
  +hb: CV.BigOk(u, T10, L, E, S16), +vMD: {1n+U32.to_nat(MD) == N.D(32n, 1n) : Nat},
  +eB: {B == 524288 : U32}, +vB: {U32.to_nat(B) == N.D(19n, 1n) : Nat}, +h0L: {U32.is_lt(0, L) == True{} : Bool},
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  cg_wasm.in_subset.of(f, p, ds, i, m, gs, S16, MD, u.cg.bundle.sym(ds, u, T10, L, E, S16, MD, B, hb, vMD, eB, vB, h0L), rd, small, safe)

def cg_wasm.in_subset(
  +f: Nat, +p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  safe: @+n:Nat -> {cg.result(n, Cg.Cg.compile(ds), i, m) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> {Wa.Wasm.run(f, C.Compiler.module.cg(Cg.Cg.compile(ds)), i, Wa.Wasm.Engine{m, gs}) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}:
  cg_wasm.in_subset.sym(f, p, ds, i, m, gs, 1n, 1024, 8000, 8192, 65536, 4294967295, 524288,
    ({==}, ({==}, (CV.val_1024(), ({==}, ({==}, (CV.val_8192(), N.val_65536())))))),
    M.val_MAX(), {==}, CSz.val_B(), {==}, rd, small, safe)
