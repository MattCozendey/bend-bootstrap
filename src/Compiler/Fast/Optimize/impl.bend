import Base
import ../../../Shared/shared.bend as Sd
import ../State/impl.bend as S
import ../Index/impl.bend as I
import ../Dense/impl.bend as H

# Only use this pass inside an unpublished atomic batch. No observer may
# depend on intermediate roots, allocation order, edit count or notifications.
# Keep insertion order and every shadowed definition in the published Book.

# A push can expose just one reducible pair. Rewriting it either pops
# the previous edit or keeps its name and insertion status.
# Neither creates a new pair inside the already normalized stack.
def eligible(+older: S.Edit, +newer: S.Edit) -> Bool:
  match older newer:
    case S.Edit.delete{_} _: False{}
    case _ S.Edit.insert{_}: False{}
    case _ _: Sd.Name.is_eq(I.target(older), I.target(newer))

def merge(hit: Bool, stack: List<&2, S.Edit>, newer: S.Edit) -> List<&2, S.Edit>:
  match hit:
    case False{}: newer <> stack
    case True{}:
      match stack newer:
        case Con{S.Edit.insert{_}, tail} S.Edit.delete{_}: tail
        case Con{S.Edit.insert{_}, tail} S.Edit.replace{d}: S.Edit.insert{d} <> tail
        case Con{S.Edit.replace{_}, tail} S.Edit.delete{k}: S.Edit.delete{k} <> tail
        case Con{S.Edit.replace{_}, tail} S.Edit.replace{d}: S.Edit.replace{d} <> tail
        case _ _: newer <> stack

def push_spec(+stack: List<&2, S.Edit>, +e: S.Edit) -> List<&2, S.Edit>:
  match stack:
    case Nil{}: [e]
    case Con{+older, _}: merge(eligible(older, e), stack, e)

# Do not evaluate the remainder of two names after the first mismatch.
def compare(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>, ok: Bool) -> Bool:
  match xs ys ok:
    case Nil{} Nil{} _: ok
    case Con{x, a} Con{y, b} True{}: compare(a, b, Sd.Byte.is_eq(x, y))
    case _ _ _: False{}

def eligible_fast(+older: S.Edit, +newer: S.Edit) -> Bool:
  match older newer:
    case S.Edit.delete{_} _: False{}
    case _ S.Edit.insert{_}: False{}
    case _ _: compare(I.target(older), I.target(newer), True{})

def check(stack: List<&2, S.Edit>, e: S.Edit) -> Bool:
  match stack:
    case Nil{}: False{}
    case Con{older, _}: eligible_fast(older, e)

def push(+stack: List<&2, S.Edit>, +e: S.Edit) -> List<&2, S.Edit>:
  merge(check(stack, e), stack, e)

# Charge one unit per consumed edit, including misses. Each unit tests at
# most one pair of names. Return the untouched suffix by reference.
def run(fuel: Nat, stack: List<&2, S.Edit>, es: List<&2, S.Edit>) -> List<&2, S.Edit>:
  match fuel es:
    case 0n _: List.reverse.go(&2, S.Edit, stack, es)
    case 1n+_ Nil{}: List.reverse(&2, S.Edit, stack)
    case 1n+k Con{e, more}: run(k, push(stack, e), more)

def reduce(fuel: Nat, es: List<&2, S.Edit>) -> List<&2, S.Edit>:
  run(fuel, [], es)

def batch(fuel: Nat, es: List<&2, S.Edit>, index: I.Index) -> I.Index:
  I.Index.batch(reduce(fuel, es), index)

# The name pool is fixed for the whole snapshot lineage. Existing handles
# keep their spelling even when every edit for that spelling cancels.
def dense(fuel: Nat, es: List<&2, S.Edit>, s: H.Snapshot) -> H.Snapshot:
  H.Snapshot.batch(reduce(fuel, es), s)
