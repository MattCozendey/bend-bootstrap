import Base

# Sort
# ====
#
# Stable O(n log n) merge sort by a compile-time comparator (~before), plus
# insertion into a small sorted list (for bounded top-k). Merge is associative
# so runs built in parallel join with the same step.

def Sort.insert.if(~A: Data, b: Bool, x: A, y: A, r: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match b:
    case True{}:
      Con{x, Con{y, r}}
    case False{}:
      Con{y, more(Unit{})}

# x in sorted xs; x precedes y when before(x, y) is True
def Sort.insert(~A: Data, ~before: A -> A -> Bool, +x: A, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +r}:
      Sort.insert.if(~A, before(x, y), x, y, r, u => Sort.insert(~A, ~before, x, r))

def Sort.merge.if(~A: Data, b: Bool, x: A, rest: List<&2, A> -> List<&2, A>, y: A, yr: List<&2, A>, more: (List<&2, A> -> List<&2, A>) -> List<&2, A>) -> List<&2, A>:
  match b:
    case True{}:
      Con{y, more(rest)}
    case False{}:
      Con{x, rest(Con{y, yr})}

def Sort.merge.step(~A: Data, ~before: A -> A -> Bool, +x: A, ys: List<&2, A>, rest: List<&2, A> -> List<&2, A>) -> List<&2, A>:
  match ys:
    case Nil{}:
      Con{x, rest(Nil{})}
    case Con{+y, +yr}:
      Sort.merge.if(~A, before(y, x), x, rest, y, yr, r => Sort.merge.step(~A, ~before, x, yr, r))

# merge two sorted lists; stable: elements from xs stay ahead on ties
def Sort.merge(~A: Data, ~before: A -> A -> Bool, xs: List<&2, A>, ys: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      ys
    case Con{x, xr}:
      Sort.merge.step(~A, ~before, x, ys, zs => Sort.merge(~A, ~before, xr, zs))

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
