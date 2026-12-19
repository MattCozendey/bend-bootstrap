# Exercise the compiler's real lookup routines with small placeholder bodies.
import Base
import ../../src/Shared/shared.bend as Sd
import ../../src/Book/impl.bend as B
import ../../src/Compiler/Fast/Index/impl.bend as I
import ../../src/Compiler/Fast/Names/impl.bend as P
import ../../src/Compiler/Fast/Binding/impl.bend as R
import ../../src/Compiler/Fast/Dense/impl.bend as H
import ../../src/Compiler/Fast/State/impl.bend as S

def prepend(b: U32, tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Sd.Byte.from_u32(b) <> tail

def empty() -> List<&2, Word(8n)>:
  []

def book() -> List<&2, B.Def>:
  []

def cons(k: List<&2, Word(8n)>, i: Nat, ds: List<&2, B.Def>) -> List<&2, B.Def>:
  B.Def{k, B.Term.Rfl{}, B.Term.Var{i}, False{}} <> ds

def index(ds: List<&2, B.Def>) -> I.Index:
  I.Index.from(ds)

def pool(ds: List<&2, B.Def>, end: U32) -> Maybe<P.Pool>:
  P.Pool.from(ds, end)

def find(p: P.Pool, k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  P.Pool.id(p, k)

def prepare(p: P.Pool, id: U32, ix: I.Index) -> Maybe<&2, R.Binding>:
  R.Binding.prepare(p, id, ix)

def refresh(r: Maybe<&2, R.Binding>, ix: I.Index) -> Maybe<&2, R.Binding>:
  R.Binding.refresh(r, ix)

def read(r: Maybe<&2, R.Binding>) -> Maybe<B.Def>:
  R.Binding.read(r)

def named(ix: I.Index, k: List<&2, Word(8n)>) -> Maybe<B.Def>:
  I.Index.get(ix, k)

def by_id(p: P.Pool, id: U32, ix: I.Index) -> Maybe<B.Def>:
  P.Pool.get(p, id, ix)

def snapshot(p: P.Pool, ds: List<&2, B.Def>) -> H.Snapshot:
  H.Snapshot.from(p, ds)

def handle(id: U32) -> H.Handle:
  H.Handle.from(id)

def direct(s: H.Snapshot, h: H.Handle) -> Maybe<B.Def>:
  H.Snapshot.read(s, h)

def shadow(s: H.Snapshot, k: List<&2, Word(8n)>, i: Nat) -> H.Snapshot:
  H.Snapshot.apply(s, S.Edit.insert{B.Def{k, B.Term.Rfl{}, B.Term.Var{i}, False{}}})

def remove(s: H.Snapshot, k: List<&2, Word(8n)>) -> H.Snapshot:
  H.Snapshot.apply(s, S.Edit.delete{k})
