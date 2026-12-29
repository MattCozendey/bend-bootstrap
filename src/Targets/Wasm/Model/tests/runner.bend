# runner: the model of WASM (src/Targets/Wasm/Model/impl.bend) as a session (README 1.3), for
# src/Targets/Wasm/Model/scripts/WasmTests.lean (Model.ofRunner), whose engine and fuel it has (Model.ofBook). The
# input and each response is an action, and each request is what the model gives for it: a byte for
# how it ends, and its values. The instances have numbers, the oldest 0.
#
#   1 bits module                  Wasm.instantiate; an instance gets the next number, which the
#                                  reply has after its byte
#   2 instance depth name args     Wasm.invoke; the instance is then the one after it
#   3 instance name                Wasm.get
#
# bits is 1 when the engine's first 100000 bits are True. depth is 0, or how many frames the engine
# holds at each of its next depth + 1 calls; past a call that it refuses, it grants each. An
# instance's number has 4 bytes, the lowest first; so has the length of an invoked name, before its
# bytes. A value is a byte for its kind, then its bytes, the lowest first (Value.put), and an
# argument has zeros after them, up to 17 bytes. The action 0 is the host's (runner.ts).

import Base
import ../../../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../impl.bend as W

type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

# what an action gives, and the instances after it
type Did is Data:
  Did{reply: List<&2, Word(8n)>, insts: List<&2, W.Wasm.Instance>}

# the byte n alone
def Said.of(n: U32) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(n), Nil{}}

# Numbers and values
# ------------------

# the k bytes of w, the lowest first, then more
def Bits.put(k: Nat, w: Word(Mm.Wasm.Bytes.bits(k)), more: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case 0n:
      more
    case 1n+p:
      match w:
        case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, hi}}}}}}}}:
          Con{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, Bits.put(p, hi, more)}

# the word of the k first bytes, 0 for each one that is missing
def Bits.read(k: Nat, bs: List<&2, Word(8n)>) -> Word(Mm.Wasm.Bytes.bits(k)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      match bs:
        case Con{b, rest}:
          Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), b, Bits.read(p, rest))
        case Nil{}:
          Sd.Word.cat(8n, Mm.Wasm.Bytes.bits(p), Word.zero(8n), Bits.read(p, Nil{}))

def Number.read(bs: List<&2, Word(8n)>) -> U32:
  U32{Bits.read(4n, bs)}

def Number.put(n: U32, more: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case U32{w}:
      Bits.put(4n, w, more)

# a null's heap type stays here: the harness does not read it
def Value.put(v: Sx.Wasm.Value, more: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match v:
    case Sx.Wasm.Value.i32{n}:
      Con{Sd.Byte.from_u32(0), Number.put(n, more)}
    case Sx.Wasm.Value.i64{n}:
      Con{Sd.Byte.from_u32(1), Bits.put(8n, n, more)}
    case Sx.Wasm.Value.f32{n}:
      Con{Sd.Byte.from_u32(2), Bits.put(4n, n, more)}
    case Sx.Wasm.Value.f64{n}:
      Con{Sd.Byte.from_u32(3), Bits.put(8n, n, more)}
    case Sx.Wasm.Value.v128{n}:
      Con{Sd.Byte.from_u32(4), Bits.put(16n, n, more)}
    case Sx.Wasm.Value.extern{a}:
      Con{Sd.Byte.from_u32(5), Number.put(a, more)}
    case Sx.Wasm.Value.null{_}:
      Con{Sd.Byte.from_u32(6), more}
    case Sx.Wasm.Value.func{_}:
      Con{Sd.Byte.from_u32(7), more}
    case Sx.Wasm.Value.exn{_}:
      Con{Sd.Byte.from_u32(8), more}

def Values.put(vs: List<&2, Sx.Wasm.Value>) -> List<&2, Word(8n)>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Value.put(v, Values.put(rest))

def Heaptype.read(k: Nat, bs: List<&2, Word(8n)>) -> Sx.Wasm.Heaptype:
  match k:
    case 0n:
      Sx.Wasm.Heaptype.func{}
    case 1n:
      Sx.Wasm.Heaptype.nofunc{}
    case 2n:
      Sx.Wasm.Heaptype.extern{}
    case 3n:
      Sx.Wasm.Heaptype.noextern{}
    case 4n:
      Sx.Wasm.Heaptype.exn{}
    case 5n:
      Sx.Wasm.Heaptype.noexn{}
    case _:
      Sx.Wasm.Heaptype.idx{Number.read(bs)}

def Null.read(bs: List<&2, Word(8n)>) -> Sx.Wasm.Value:
  match bs:
    case Con{h, rest}:
      Sx.Wasm.Value.null{Heaptype.read(U32.to_nat(Sd.Byte.to_u32(h)), rest)}
    case Nil{}:
      Sx.Wasm.Value.null{Sx.Wasm.Heaptype.func{}}

# the argument of the kind k whose bytes are bs: a script has none that is a function or an exception
def Value.read(k: Nat, bs: List<&2, Word(8n)>) -> Sx.Wasm.Value:
  match k:
    case 0n:
      Sx.Wasm.Value.i32{Number.read(bs)}
    case 1n:
      Sx.Wasm.Value.i64{Bits.read(8n, bs)}
    case 2n:
      Sx.Wasm.Value.f32{Bits.read(4n, bs)}
    case 3n:
      Sx.Wasm.Value.f64{Bits.read(8n, bs)}
    case 4n:
      Sx.Wasm.Value.v128{Bits.read(16n, bs)}
    case 5n:
      Sx.Wasm.Value.extern{Number.read(bs)}
    case _:
      Null.read(bs)

def Values.read(n: Nat, bs: List<&2, Word(8n)>) -> List<&2, Sx.Wasm.Value>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      match bs:
        case Nil{}:
          Nil{}
        case Con{k, +rest}:
          Con{Value.read(U32.to_nat(Sd.Byte.to_u32(k)), rest), Values.read(p, List.drop(&2, Word(8n), rest, 16n))}

# Actions
# -------

# whether the byte is not 0
def Flag.read(b: Word(8n)) -> Bool:
  Bool.not(Sd.Word.is_zero(8n, b))

def Engine.bits(some: Bool) -> List<&2, Bool>:
  match some:
    case True{}:
      List.replicate(Bool, U32.to_nat(100000), True{})
    case False{}:
      Nil{}

def Engine.calls(+depth: Nat, cs: List<&2, Nat>) -> List<&2, Nat>:
  match depth:
    case 0n:
      cs
    case 1n+p:
      List.replicate(Nat, 2n+p, 1n+p)

def fuel() -> Nat:
  U32.to_nat(16000000)

def Made.did(m: W.Wasm.Made, +insts: List<&2, W.Wasm.Instance>) -> Did:
  match m:
    case W.Wasm.Made.instance{i, _}:
      Did{Con{Sd.Byte.from_u32(0), Number.put(U32.from_nat(List.length(&2, W.Wasm.Instance, insts)), Nil{})}, List.append(&2, W.Wasm.Instance, insts, [i])}
    case W.Wasm.Made.unsupported{}:
      Did{Said.of(1), insts}
    case W.Wasm.Made.refused{}:
      Did{Said.of(2), insts}
    case W.Wasm.Made.out_of_memory{}:
      Did{Said.of(3), insts}
    case W.Wasm.Made.trap{}:
      Did{Said.of(4), insts}
    case W.Wasm.Made.exception{}:
      Did{Said.of(5), insts}
    case W.Wasm.Made.out_of_stack{}:
      Did{Said.of(6), insts}
    case W.Wasm.Made.not_done{}:
      Did{Said.of(7), insts}

def Instance.at_depth(i: W.Wasm.Instance, depth: Nat) -> W.Wasm.Instance:
  match i:
    case W.Wasm.Instance{fx, s, cs}:
      W.Wasm.Instance{fx, s, Engine.calls(depth, cs)}

# the instance on an engine that grants each call
def Instance.granted(i: W.Wasm.Instance) -> W.Wasm.Instance:
  match i:
    case W.Wasm.Instance{fx, s, _}:
      W.Wasm.Instance{fx, s, Nil{}}

def Invoked.did(r: W.Wasm.Invoked, insts: List<&2, W.Wasm.Instance>, n: Nat) -> Did:
  match r:
    case W.Wasm.Invoked.values{vs, i, _}:
      Did{Con{Sd.Byte.from_u32(0), Values.put(vs)}, List.set(&2, W.Wasm.Instance, insts, n, i)}
    case W.Wasm.Invoked.trap{i}:
      Did{Said.of(1), List.set(&2, W.Wasm.Instance, insts, n, i)}
    case W.Wasm.Invoked.exception{i}:
      Did{Said.of(2), List.set(&2, W.Wasm.Instance, insts, n, i)}
    case W.Wasm.Invoked.out_of_stack{i}:
      Did{Said.of(3), List.set(&2, W.Wasm.Instance, insts, n, Instance.granted(i))}
    case W.Wasm.Invoked.not_done{}:
      Did{Said.of(4), insts}
    case W.Wasm.Invoked.unsupported{}:
      Did{Said.of(5), insts}

def Got.said(v: Maybe<&2, Sx.Wasm.Value>) -> List<&2, Word(8n)>:
  match v:
    case Some{x}:
      Con{Sd.Byte.from_u32(0), Value.put(x, Nil{})}
    case None{}:
      Said.of(1)

# an action that is none of the three, or names no instance
def Wrong.did(insts: List<&2, W.Wasm.Instance>) -> Did:
  Did{Said.of(255), insts}

def Invoke.on(i: Maybe<&2, W.Wasm.Instance>, depth: Nat, insts: List<&2, W.Wasm.Instance>, n: Nat, +size: Nat, +bs: List<&2, Word(8n)>) -> Did:
  match i:
    case None{}:
      Wrong.did(insts)
    case Some{x}:
      Invoked.did(W.Wasm.invoke(fuel, Instance.at_depth(x, depth), List.take(&2, Word(8n), bs, size),
        Values.read(List.length(&2, Word(8n), bs), List.drop(&2, Word(8n), bs, size))), insts, n)

def Get.on(i: Maybe<&2, W.Wasm.Instance>, insts: List<&2, W.Wasm.Instance>, name: List<&2, Word(8n)>) -> Did:
  match i:
    case None{}:
      Wrong.did(insts)
    case Some{x}:
      Did{Got.said(W.Wasm.get(x, name)), insts}

def Act.invoke(+insts: List<&2, W.Wasm.Instance>, +n: Nat, bs: List<&2, Word(8n)>) -> Did:
  match bs:
    case Nil{}:
      Wrong.did(insts)
    case Con{depth, +rest}:
      Invoke.on(List.get(&2, W.Wasm.Instance, insts, n), U32.to_nat(Sd.Byte.to_u32(depth)), insts, n, U32.to_nat(Number.read(rest)), List.drop(&2, Word(8n), rest, 4n))

# 2^16 pages, the spec's own limit for memories of 32-bit addresses
def Engine.pages(n: U32) -> Word(64n):
  match n:
    case U32{w}:
      Sd.Word.pad(32n, 32n, w)

def Act.instantiate(insts: List<&2, W.Wasm.Instance>, bs: List<&2, Word(8n)>) -> Did:
  match bs:
    case Nil{}:
      Wrong.did(insts)
    case Con{some, w}:
      Made.did(W.Wasm.instantiate(fuel, w,
        W.Wasm.Engine{Engine.pages(65536), Nil{}, True{}, Nil{}, Engine.bits(Flag.read(some))}), insts)

def Act.on(op: Nat, +insts: List<&2, W.Wasm.Instance>, +bs: List<&2, Word(8n)>) -> Did:
  match op:
    case 1n:
      Act.instantiate(insts, bs)
    case 2n:
      Act.invoke(insts, U32.to_nat(Number.read(bs)), List.drop(&2, Word(8n), bs, 4n))
    case 3n:
      Get.on(List.get(&2, W.Wasm.Instance, insts, U32.to_nat(Number.read(bs))), insts, List.drop(&2, Word(8n), bs, 4n))
    case _:
      Wrong.did(insts)

def Act.run(insts: List<&2, W.Wasm.Instance>, bs: List<&2, Word(8n)>) -> Did:
  match bs:
    case Nil{}:
      Wrong.did(insts)
    case Con{op, rest}:
      Act.on(U32.to_nat(Sd.Byte.to_u32(op)), insts, rest)

# The session
# -----------

def Did.ask(d: Did, go: List<&2, W.Wasm.Instance> -> List<&2, Word(8n)> -> Live) -> Live:
  match d:
    case Did{r, insts}:
      Do{r, go(insts)}

def Runner.session(n: Nat, insts: List<&2, W.Wasm.Instance>, q: List<&2, Word(8n)>) -> Live:
  match n:
    case 0n:
      End{}
    case 1n+m:
      Did.ask(Act.run(insts, q), next => r => Runner.session(m, next, r))

def main(i: List<&2, Word(8n)>) -> Live:
  Runner.session(U32.to_nat(4294967295), Nil{}, i)
