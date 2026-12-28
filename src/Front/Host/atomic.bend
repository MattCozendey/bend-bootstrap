import Base

# Array.atomic in Bend
# ====================
#
# What a module has in place of Base's operations of Array.atomic, as ./impl.bend has it for IO: a def Host.k takes the
# place of Base's k. ./float.bend has the one on floats.
#
# An array has one owner, so on any number of threads each is a read and then a write. As Array.get and Array.set do,
# they take an index past the end modulo the size. The result is the array and the value that was there before.

def Atomic.put(~f: U32 -> U32 -> U32, i: U32, v: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, +x) = r
  (Array.set(U32, a, i, f(x, v)), x)

def Host.Array.atomic.add(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Atomic.put(~U32.add, i, v, Array.get(U32, a, i))

def Host.Array.atomic.min(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Atomic.put(~U32.min, i, v, Array.get(U32, a, i))

def Host.Array.atomic.max(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Atomic.put(~U32.max, i, v, Array.get(U32, a, i))

def Host.Array.atomic.and(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Atomic.put(~U32.and, i, v, Array.get(U32, a, i))

def Host.Array.atomic.or(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Atomic.put(~U32.or, i, v, Array.get(U32, a, i))

def Host.Array.atomic.xor(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Atomic.put(~U32.xor, i, v, Array.get(U32, a, i))

def Host.Array.atomic.exch(a: Array<U32>, +i: U32, +v: U32) -> Array<U32> & U32:
  Array.swap(U32, a, i, v)

def Atomic.cas(i: U32, x: U32, v: U32, r: Array<U32> & U32) -> Array<U32> & U32:
  (a, +o) = r
  (Array.set(U32, a, i, Bool.pick(U32, U32.is_eq(o, x), v, o)), o)

# writes v when the old value is x
def Host.Array.atomic.cas(a: Array<U32>, +i: U32, +x: U32, +v: U32) -> Array<U32> & U32:
  Atomic.cas(i, x, v, Array.get(U32, a, i))
