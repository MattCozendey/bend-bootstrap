import Base

# Array
# =====
#
# The one file that holds the array with one owner (TODO.md 1.1, point 9). Nothing else in
# the store mentions Base's Array, so only this file changes when std:// replaces Base.

# Types
# -----

# greatest capacity of one single-owner array (2^31; Base's Array.size wraps U32 at 2^32)
def Arr.MAX() -> U32:
  2147483648

# a single-owner array (kind Type, not Data)
type Arr<-T: Type> is Type:
  Arr{raw: Array<T>}

# Operations
# ----------

# an array of 2^d cells, each holding v
def Arr.new(-T: Data, d: Nat, v: T) -> Arr<T>:
  Arr{Array.new(T, d, v)}

def Arr.size.wrap(-T: Type, r: Array<T> & U32) -> Arr<T> & U32:
  (raw, n) = r
  (Arr{raw}, n)

# the array and its capacity
def Arr.size(-T: Type, a: Arr<T>) -> Arr<T> & U32:
  match a:
    case Arr{raw}:
      Arr.size.wrap(T, Array.size(T, raw))

def Arr.get.wrap(-T: Data, r: Array<T> & T) -> Arr<T> & T:
  (raw, v) = r
  (Arr{raw}, v)

# the array and the value at index i
def Arr.get(-T: Data, a: Arr<T>, i: U32) -> Arr<T> & T:
  match a:
    case Arr{raw}:
      Arr.get.wrap(T, Array.get(T, raw, i))

# the array with v written at index i
def Arr.set(-T: Type, a: Arr<T>, i: U32, v: T) -> Arr<T>:
  match a:
    case Arr{raw}:
      Arr{Array.set(T, raw, i, v)}

def Arr.swap.wrap(-T: Type, r: Array<T> & T) -> Arr<T> & T:
  (raw, old) = r
  (Arr{raw}, old)

# the array with v written at index i, and the old value that was there
def Arr.swap(-T: Type, a: Arr<T>, i: U32, v: T) -> Arr<T> & T:
  match a:
    case Arr{raw}:
      Arr.swap.wrap(T, Array.swap(T, raw, i, v))

# double an array of depth d (capacity 2^d), filling the upper half with v
def Arr.grow(-T: Data, a: Arr<T>, d: Nat, v: T) -> Arr<T>:
  match a:
    case Arr{raw}:
      Arr{ANode{raw, Array.new(T, d, v)}}

def Arr.clone.wrap(-T: Data, r: Array<T> & Array<T>) -> Arr<T> & Arr<T>:
  (a, b) = r
  (Arr{a}, Arr{b})

# two independent single-owner arrays with the same cells
def Arr.clone(-T: Data, a: Arr<T>) -> Arr<T> & Arr<T>:
  match a:
    case Arr{raw}:
      Arr.clone.wrap(T, Array.clone(T, raw))

# Spec read
# ---------

def Arr.cap.pick(-T: Type, r: Arr<T> & U32) -> U32:
  (_, n) = r
  n

# the capacity of a without threading the array back, for specs and laws
def Arr.cap(-T: Type, a: Arr<T>) -> U32:
  Arr.cap.pick(T, Arr.size(T, a))

def Arr.at.pick(-T: Data, r: Arr<T> & T) -> Maybe<&2, T>:
  (_, v) = r
  Some{v}

def Arr.at.if(-T: Data, ok: Bool, a: Arr<T>, i: U32) -> Maybe<&2, T>:
  match ok:
    case True{}:
      Arr.at.pick(T, Arr.get(T, a, i))
    case False{}:
      None{}

def Arr.at.sized(-T: Data, +i: U32, r: Arr<T> & U32) -> Maybe<&2, T>:
  (a, n) = r
  Arr.at.if(T, U32.is_lt(i, n), a, i)

# the value at index i, or None when i is past the capacity; for specs and laws
def Arr.at(-T: Data, a: Arr<T>, +i: U32) -> Maybe<&2, T>:
  Arr.at.sized(T, i, Arr.size(T, a))
