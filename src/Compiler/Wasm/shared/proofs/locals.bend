# Facts about Wasm: a local after writes to it
# ============================================

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Shared/proofs/kit.bend as K
import ./index.bend as I
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321

def Values() -> Data:
  List<&2, Sx.Wasm.Value>

def put(+ls: Values(), +t: U32, v: Sx.Wasm.Value) -> Values():
  Ex.Wasm.put(Sx.Wasm.Value, ls, t, v)

def InLocals(t: U32, ls: Values()) -> Data:
  {Nat.is_lt(U32.to_nat(t), List.length(&2, Sx.Wasm.Value, ls)) == True{} : Bool}

def put.set(+ls: Values(), +t: U32, +v: Sx.Wasm.Value) -> {put(ls, t, v) == List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), v) : Values()}:
  %I.put(Sx.Wasm.Value, ls, U32.to_nat(t), v, Dou.fits.u32(t)) : {put(ls, t, v) == _ : Values()}
  Equal.cong(U32, Values(), u => put(ls, u, v), t, U32.from_nat(U32.to_nat(t)), Equal.sym(U32, U32.from_nat(U32.to_nat(t)), t, U321.back(t)))

# the local t, after a write to it
def at.put(+ls: Values(), +t: U32, +v: Sx.Wasm.Value, +h: InLocals(t, ls)) -> {Ex.Wasm.at(Sx.Wasm.Value, put(ls, t, v), t) == Some{v} : Maybe<&2, Sx.Wasm.Value>}:
  +us = List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), v)
  %Equal.sym(Values(), put(ls, t, v), us, put.set(ls, t, v)) : {Ex.Wasm.at(Sx.Wasm.Value, _, t) == Some{v} : Maybe<&2, Sx.Wasm.Value>}
  %U321.back(t) : {Ex.Wasm.at(Sx.Wasm.Value, us, _) == Some{v} : Maybe<&2, Sx.Wasm.Value>}
  Equal.trans(Maybe<&2, Sx.Wasm.Value>, Ex.Wasm.at(Sx.Wasm.Value, us, U32.from_nat(U32.to_nat(t))), List.get(&2, Sx.Wasm.Value, us, U32.to_nat(t)), Some{v}, I.at(Sx.Wasm.Value, us, U32.to_nat(t), Dou.fits.u32(t)), I.get.set(Sx.Wasm.Value, ls, U32.to_nat(t), v, h))

def set.set(ls: Values(), i: Nat, -v: Sx.Wasm.Value, +w: Sx.Wasm.Value) -> {List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, i, v), i, w) == List.set(&2, Sx.Wasm.Value, ls, i, w) : Values()}:
  match ls i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      Equal.cong(Values(), Values(), l => Con{x, l}, List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, rest, p, v), p, w), List.set(&2, Sx.Wasm.Value, rest, p, w), set.set(rest, p, v, w))

def put.put(+ls: Values(), +t: U32, +v: Sx.Wasm.Value, +w: Sx.Wasm.Value) -> {put(put(ls, t, v), t, w) == put(ls, t, w) : Values()}:
  +i = U32.to_nat(t)
  %Equal.sym(Values(), put(ls, t, v), List.set(&2, Sx.Wasm.Value, ls, i, v), put.set(ls, t, v)) : {put(_, t, w) == put(ls, t, w) : Values()}
  %Equal.sym(Values(), put(List.set(&2, Sx.Wasm.Value, ls, i, v), t, w), List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, i, v), i, w), put.set(List.set(&2, Sx.Wasm.Value, ls, i, v), t, w)) : {_ == put(ls, t, w) : Values()}
  %Equal.sym(Values(), put(ls, t, w), List.set(&2, Sx.Wasm.Value, ls, i, w), put.set(ls, t, w)) : {List.set(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, i, v), i, w) == _ : Values()}
  set.set(ls, i, v, w)

def set.len(ls: Values(), i: Nat, -v: Sx.Wasm.Value) -> {List.length(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, i, v)) == List.length(&2, Sx.Wasm.Value, ls) : Nat}:
  match ls i:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, rest, p, v)), List.length(&2, Sx.Wasm.Value, rest), set.len(rest, p, v))

# a write leaves the number of locals
def in.put(+ls: Values(), +t: U32, +v: Sx.Wasm.Value, h: InLocals(t, ls)) -> InLocals(t, put(ls, t, v)):
  %Equal.sym(Values(), put(ls, t, v), List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), v), put.set(ls, t, v)) : InLocals(t, _)
  %Equal.sym(Nat, List.length(&2, Sx.Wasm.Value, List.set(&2, Sx.Wasm.Value, ls, U32.to_nat(t), v)), List.length(&2, Sx.Wasm.Value, ls), set.len(ls, U32.to_nat(t), v)) : {Nat.is_lt(U32.to_nat(t), _) == True{} : Bool}
  h
