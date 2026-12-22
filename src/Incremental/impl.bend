import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk

# Incremental
# ===========
#
# Target-independent contracts for incremental compilation and fueled
# optimization: Core book deltas (DefDelta), resumable fuel-to-fixpoint
# state machines (Fuel.advance), and origin side-table entries (Origin).

# Core Def Deltas
# ---------------

# an edit to a Core book: replace/insert a def by name, or remove a def by name
type DefDelta is Data:
  DefDelta.upsert{d: Bk.Def}
  DefDelta.remove{k: List<&2, Word(8n)>}

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def Book.remove.if(hit: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# ds with every def named k removed
def Book.remove(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Book.remove.if(Sd.Name.is_eq(Def.name(d), k), d, Book.remove(rest, k))

# ds with d replacing any existing def of the same name (or prepended)
def Book.upsert(ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  Con{d, Book.remove(ds, Def.name(d))}

def Book.apply_delta(ds: List<&2, Bk.Def>, delta: DefDelta) -> List<&2, Bk.Def>:
  match delta:
    case DefDelta.upsert{d}:
      Book.upsert(ds, d)
    case DefDelta.remove{k}:
      Book.remove(ds, k)

def Book.apply_deltas.go(deltas: List<&2, DefDelta>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match deltas:
    case Nil{}:
      ds
    case Con{delta, rest}:
      Book.apply_deltas.go(rest, Book.apply_delta(ds, delta))

# reference semantics of applying a sequence of deltas in order
def Book.apply_deltas(ds: List<&2, Bk.Def>, deltas: List<&2, DefDelta>) -> List<&2, Bk.Def>:
  Book.apply_deltas.go(deltas, ds)

# Resumable Fuel-to-Fixpoint
# --------------------------

# whether an optimization pass reached its fixpoint or stopped on fuel
type FuelStatus is Data:
  FuelStatus.fixpoint{}
  FuelStatus.out_of_fuel{}

# output of advancing a resumable optimization state with a fuel budget
type FuelResult<-S: Data> is Data:
  FuelResult{state: S, status: FuelStatus, left: U32}

def Word.dec(n: Nat, w: Word(n)) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{True{}, t}:
          WCon{False{}, t}
        case WCon{False{}, t}:
          WCon{True{}, Word.dec(p, t)}

def U32.dec(a: U32) -> U32:
  match a:
    case U32{w}:
      U32{Word.dec(32n, w)}

def Fuel.step_one.of(-S: Data, next: Maybe<&2, S>, s: S, left: U32) -> FuelResult<S>:
  match next:
    case None{}:
      FuelResult{s, FuelStatus.fixpoint{}, left}
    case Some{s2}:
      FuelResult{s2, FuelStatus.out_of_fuel{}, U32.dec(left)}

def Fuel.step_one(~S: Data, ~step: S -> Maybe<&2, S>, r: FuelResult<S>) -> FuelResult<S>:
  match r:
    case FuelResult{s, FuelStatus.fixpoint{}, left}:
      FuelResult{s, FuelStatus.fixpoint{}, left}
    case FuelResult{+s, FuelStatus.out_of_fuel{}, left}:
      Fuel.step_one.of(S, step(s), s, left)

def Fuel.advance.bit(~S: Data, ~step: S -> Maybe<&2, S>, b: Bool, r: FuelResult<S>) -> FuelResult<S>:
  match b:
    case True{}:
      Fuel.step_one(~S, ~step, r)
    case False{}:
      r

# run step at most n times (binary recursion over q bits, no unary Nat)
def Fuel.advance.go(~S: Data, ~step: S -> Maybe<&2, S>, +q: Nat, n: Word(q), z: Bool, r: FuelResult<S>) -> FuelResult<S>:
  match q:
    case 0n:
      r
    case 1n+p:
      match n:
        case WCon{b, +t}:
          match z:
            case True{}:
              r
            case False{}:
              match r:
                case FuelResult{s, FuelStatus.fixpoint{}, left}:
                  FuelResult{s, FuelStatus.fixpoint{}, left}
                case FuelResult{s, FuelStatus.out_of_fuel{}, left}:
                  +zt = Sd.Word.is_zero(p, t)
                  Fuel.advance.go(~S, ~step, p, t, zt,
                    Fuel.advance.go(~S, ~step, p, t, zt,
                      Fuel.advance.bit(~S, ~step, b, FuelResult{s, FuelStatus.out_of_fuel{}, left})))

# advance state s by at most fuel steps of step (None = fixpoint reached),
# returning the new state, status, and remaining fuel
def Fuel.advance(~S: Data, ~step: S -> Maybe<&2, S>, +fuel: U32, s: S) -> FuelResult<S>:
  match fuel:
    case U32{+w}:
      Fuel.advance.go(~S, ~step, 32n, w, Sd.Word.is_zero(32n, w), FuelResult{s, FuelStatus.out_of_fuel{}, U32{w}})

# resume a previous FuelResult with extra fuel: fixpoint is a no-op that adds
# extra to remaining fuel; out_of_fuel continues from the saved state
def Fuel.resume(~S: Data, ~step: S -> Maybe<&2, S>, extra: U32, prev: FuelResult<S>) -> FuelResult<S>:
  match prev:
    case FuelResult{s, FuelStatus.fixpoint{}, left}:
      FuelResult{s, FuelStatus.fixpoint{}, U32.add(left, extra)}
    case FuelResult{s, FuelStatus.out_of_fuel{}, _}:
      Fuel.advance(~S, ~step, extra, s)

def Fuel.left(-S: Data, r: FuelResult<S>) -> U32:
  match r:
    case FuelResult{_, _, left}:
      left

# Traceability Side-Table
# -----------------------

# side-table entry excluded from term equality and structural hashes:
# tracks original def name and optional parent origin for inlined/fused code
type Origin is Data:
  Origin{id: U32, def_name: List<&2, Word(8n)>, parent: Maybe<&2, U32>}
