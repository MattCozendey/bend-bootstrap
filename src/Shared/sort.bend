import Base

# Sort
# ====
#
# Stable O(n log n) merge sort by a compile-time comparator (~before), plus
# insertion into a small sorted list (for bounded top-k). Merge is associative
# so runs built in parallel join with the same step.

def Sort.insert.go(~A: Data, ~before: A -> A -> Bool, xs: List<&2, A>, hit: Bool, +x: A, y: A) -> List<&2, A>:
  match xs hit:
    case r True{}:
      Con{x, Con{y, r}}
    case Nil{} False{}:
      Con{y, [x]}
    case Con{+z, +r} False{}:
      Con{y, Sort.insert.go(~A, ~before, r, before(x, z), x, z)}

# x in sorted xs; x precedes y when before(x, y) is True
def Sort.insert(~A: Data, ~before: A -> A -> Bool, +x: A, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +r}:
      Sort.insert.go(~A, ~before, r, before(x, y), x, y)

def Sort.merge.go(~A: Data, ~before: A -> A -> Bool, xr: List<&2, A>, yr: List<&2, A>, take_y: Bool, +x: A, +y: A) -> List<&2, A>:
  match xr yr take_y:
    case _ Nil{} True{}:
      Con{y, Con{x, xr}}
    case _ Con{+y2, +yr2} True{}:
      Con{y, Sort.merge.go(~A, ~before, xr, yr2, before(y2, x), x, y2)}
    case Nil{} _ False{}:
      Con{x, Con{y, yr}}
    case Con{+x2, +xr2} _ False{}:
      Con{x, Sort.merge.go(~A, ~before, xr2, yr, before(y, x2), x2, y)}

# merge two sorted lists; stable: elements from xs stay ahead on ties
def Sort.merge(~A: Data, ~before: A -> A -> Bool, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  match xs ys:
    case Nil{} _:
      ys
    case _ Nil{}:
      xs
    case Con{+x, +xr} Con{+y, +yr}:
      Sort.merge.go(~A, ~before, xr, yr, before(y, x), x, y)

def Sort.carry(~A: Data, ~before: A -> A -> Bool, stack: List<&2, Maybe<&2, List<&2, A>>>, run: List<&2, A>) -> List<&2, Maybe<&2, List<&2, A>>>:
  match stack:
    case Nil{}:
      [Some{run}]
    case Con{None{}, rest}:
      Con{Some{run}, rest}
    case Con{Some{old}, rest}:
      Con{None{}, Sort.carry(~A, ~before, rest, Sort.merge(~A, ~before, old, run))}

def Sort.push(~A: Data, ~before: A -> A -> Bool, xs: List<&2, A>, stack: List<&2, Maybe<&2, List<&2, A>>>) -> List<&2, Maybe<&2, List<&2, A>>>:
  match xs:
    case Nil{}:
      stack
    case Con{x, rest}:
      Sort.push(~A, ~before, rest, Sort.carry(~A, ~before, stack, [x]))

def Sort.flush(~A: Data, ~before: A -> A -> Bool, stack: List<&2, Maybe<&2, List<&2, A>>>, acc: List<&2, A>) -> List<&2, A>:
  match stack:
    case Nil{}:
      acc
    case Con{None{}, rest}:
      Sort.flush(~A, ~before, rest, acc)
    case Con{Some{old}, rest}:
      Sort.flush(~A, ~before, rest, Sort.merge(~A, ~before, old, acc))

def Sort.by(~A: Data, ~before: A -> A -> Bool, xs: List<&2, A>) -> List<&2, A>:
  Sort.flush(~A, ~before, Sort.push(~A, ~before, xs, Nil{}), Nil{})
