import Base
import ../../src/Book/impl.bend as B
import ../../src/Compiler/Fast/Packed/impl.bend as P
import ../../src/Shared/shared.bend as S
import ../../src/Wasm/impl.bend as W

def empty() -> List<&2, B.Def>:
  []

def key() -> List<&2, Word(8n)>:
  []

def prepend(b: U32, tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  S.Byte.from_u32(b) <> tail

def cons(k: List<&2, Word(8n)>, i: Nat, rest: List<&2, B.Def>) -> List<&2, B.Def>:
  B.Def{k, B.Term.Rfl{}, B.Term.Var{i}, False{}} <> rest

def build(ds: List<&2, B.Def>) -> Maybe<P.Store>:
  P.Store.from(ds)

def find(s: P.Store, k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  P.Store.find(s, k)

def read(s: P.Store, id: U32) -> U32:
  P.Store.read(s, id)

def push(s: P.Store, k: List<&2, Word(8n)>, value: U32) -> Maybe<P.Store>:
  P.Store.apply(s, k, P.Edit.push{value})

def replace(s: P.Store, k: List<&2, Word(8n)>, value: U32) -> Maybe<P.Store>:
  P.Store.apply(s, k, P.Edit.replace{value})

def pop(s: P.Store, k: List<&2, Word(8n)>) -> Maybe<P.Store>:
  P.Store.apply(s, k, P.Edit.pop{})

def ask(v: P.View, k: List<&2, Word(8n)>) -> Maybe<P.Answer>:
  P.View.ask(v, k)

def cold(ds: List<&2, B.Def>) -> P.View:
  P.View.cold{ds}

def change(s: P.Store, id: U32, row: U32) -> Maybe<P.Store>:
  P.Store.change(s, id, P.Edit.replace{row})

def load_op(base: U32) -> List<&2, W.Wasm.Instr>:
  P.read_code(base, [])

def store_op(base: U32) -> List<&2, W.Wasm.Instr>:
  P.write_code(base, [])
