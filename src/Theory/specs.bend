import Base

# Specifications
# ==============
#
# What a computation gives, said without how. When a specification has one answer for each input, any two defs that
# meet it are equal: a law of the form f(xs) == g(xs), which the compiler may use to run a proven fast def in place of
# the user's one (src/Theory/swaps.bend). Lists of U32: equal keys are equal values, so a sort has no ties. Each
# specification is Data (equations of Bools): a proof may use a hypothesis that is a function only once.
#
#   sort_unique    two sorts of one list are the same list
#   sort_fast_meets  the fast sort is a sort
#   set_unique     two sets of the numbers of one list are the same list
#   set_fast_meets the fast set is the set
#   sums_unique    two lists of the prefix sums of one list are the same list

# Sort
# ----

# xs is sorted: each number is at most the next one
def U32s.is_sorted(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{x, Con{+y, r}}:
      U32.is_le(x, y) && U32s.is_sorted(Con{y, r})
    case _:
      True{}

# how many times x is in xs
def U32s.count(+x: U32, xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{y, r}:
      Nat.add(Bool.pick(Nat, U32.is_eq(x, y), 1n, 0n), U32s.count(x, r))

def U32s.remove.then(+y: U32, m: Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match m:
    case Some{zs}:
      Some{Con{y, zs}}
    case None{}:
      None{}

def U32s.remove.if(hit: Bool, +y: U32, r: List<&2, U32>, k: Unit -> Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match hit:
    case True{}:
      Some{r}
    case False{}:
      U32s.remove.then(y, k(Unit{}))

# xs without its first x, or None when xs has no x
def U32s.remove(+x: U32, xs: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      None{}
    case Con{+y, +r}:
      U32s.remove.if(U32.is_eq(x, y), y, r, u => U32s.remove(x, r))

def U32s.is_nil(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

def U32s.is_perm.of(m: Maybe<&2, List<&2, U32>>, k: List<&2, U32> -> Bool) -> Bool:
  match m:
    case Some{zs}:
      k(zs)
    case None{}:
      False{}

# ys has each number as many times as xs has it: each number of xs, taken out of ys once, leaves nothing
def U32s.is_perm(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      U32s.is_nil(ys)
    case Con{+x, r}:
      U32s.is_perm.of(U32s.remove(x, ys), zs => U32s.is_perm(r, zs))

# ys is xs, sorted: ys is sorted, and has each number as many times as xs has it
def Sort.Spec(xs: List<&2, U32>, ys: List<&2, U32>) -> Data:
  Sigma<&2, &2, {U32s.is_sorted(ys) == True{} : Bool}, _ => {U32s.is_perm(xs, ys) == True{} : Bool}>

# LAW: two sorts of one list are the same list
law sort_unique:
  for +xs: List<&2, U32>
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for ha: Sort.Spec(xs, a)
  for hb: Sort.Spec(xs, b)
  {a == b : List<&2, U32>}

# The fast sort
# -------------
#
# A natural merge sort: the runs that do not go down, found from the right, go one by one on a stack of sorted lists,
# where a list is merged with the one below it while that one is not longer, as the digits of a binary counter; each
# list has its size beside it. O(n) on a sorted list, O(n log n) on any. Each def goes down a list, so none needs a fuel.

def Sort.merge.if(le: Bool, +x: U32, +y: U32, l: Unit -> List<&2, U32>, r: Unit -> List<&2, U32>) -> List<&2, U32>:
  match le:
    case True{}:
      Con{x, l(Unit{})}
    case False{}:
      Con{y, r(Unit{})}

# n: at least the numbers of xs and ys together, so the last case never comes
def Sort.merge.go(n: Nat, xs: List<&2, U32>, ys: List<&2, U32>) -> List<&2, U32>:
  match n xs ys:
    case _ Nil{} ys:
      ys
    case _ Con{+x, +a} Nil{}:
      Con{x, a}
    case 0n Con{+x, +a} Con{+y, +b}:
      List.append(&2, U32, Con{x, a}, Con{y, b})
    case 1n++p Con{+x, +a} Con{+y, +b}:
      Sort.merge.if(U32.is_le(x, y), x, y, u => Sort.merge.go(p, a, Con{y, b}), u => Sort.merge.go(p, Con{x, a}, b))

# a list and its size
def Sort.Sized() -> Data:
  Sigma<&2, &2, Nat, _ => List<&2, U32>>

def Sort.Run() -> Data:
  Sigma<&2, &2, Sort.Sized(), _ => List<&2, Sort.Sized()>>

def Sort.push.if(merge: Bool, +n: Nat, +a: List<&2, U32>, +m: Nat, +b: List<&2, U32>, +rest: List<&2, Sort.Sized()>, k: Nat -> List<&2, U32> -> List<&2, Sort.Sized()>) -> List<&2, Sort.Sized()>:
  match merge:
    case True{}:
      k(Nat.add(m, n), Sort.merge.go(Nat.add(m, n), b, a))
    case False{}:
      Con{(n, a), Con{(m, b), rest}}

# the stack st with the sorted list a of the size n on top
def Sort.push(st: List<&2, Sort.Sized()>, +n: Nat, +a: List<&2, U32>) -> List<&2, Sort.Sized()>:
  match st:
    case Nil{}:
      [(n, a)]
    case Con{(+m, +b), +rest}:
      Sort.push.if(Nat.is_le(m, n), n, a, m, b, rest, s => c => Sort.push(rest, s, c))

def Sort.step.if(up: Bool, +x: U32, +n: Nat, +cur: List<&2, U32>, +st: List<&2, Sort.Sized()>) -> Sort.Run():
  match up:
    case True{}:
      ((1n+n, Con{x, cur}), st)
    case False{}:
      ((1n, [x]), Sort.push(st, n, cur))

# x before the run cur: the same run when x is not above its first number, else a new one
def Sort.step(+x: U32, r: Sort.Run()) -> Sort.Run():
  match r:
    case ((_, Nil{}), st):
      ((1n, [x]), st)
    case ((+n, Con{+c, +t}), +st):
      Sort.step.if(U32.is_le(x, c), x, n, Con{c, t}, st)

# the run that xs begins with, and the stack of the sorted lists of the rest
def Sort.scan(xs: List<&2, U32>) -> Sort.Run():
  match xs:
    case Nil{}:
      ((0n, Nil{}), Nil{})
    case Con{+x, r}:
      Sort.step(x, Sort.scan(r))

def Sort.merge.with(+m: Nat, +a: List<&2, U32>, r: Sort.Sized()) -> Sort.Sized():
  match r:
    case (+n, b):
      (Nat.add(m, n), Sort.merge.go(Nat.add(m, n), a, b))

# the lists of the stack, merged into one
def Sort.merge.all(ls: List<&2, Sort.Sized()>) -> Sort.Sized():
  match ls:
    case Nil{}:
      (0n, Nil{})
    case Con{(+m, +a), rest}:
      Sort.merge.with(m, a, Sort.merge.all(rest))

def Sort.list(r: Sort.Sized()) -> List<&2, U32>:
  match r:
    case (_, b):
      b

def Sort.merge.run(r: Sort.Run()) -> List<&2, U32>:
  match r:
    case (c, st):
      Sort.list(Sort.merge.all(Con{c, st}))

def Sort.fast(xs: List<&2, U32>) -> List<&2, U32>:
  Sort.merge.run(Sort.scan(xs))

# LAW: the fast sort is a sort
law sort_fast_meets:
  for +xs: List<&2, U32>
  Sort.Spec(xs, Sort.fast(xs))

# Set
# ---

# whether x is in xs
def U32s.has(+x: U32, xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, r}:
      U32.is_eq(x, y) || U32s.has(x, r)

# each number is below the next one
def U32s.is_strict(xs: List<&2, U32>) -> Bool:
  match xs:
    case Con{x, Con{+y, r}}:
      U32.is_lt(x, y) && U32s.is_strict(Con{y, r})
    case _:
      True{}

# each number of xs is in ys
def U32s.within(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, r}:
      U32s.has(x, ys) && U32s.within(r, ys)

# ys is the set of the numbers of xs: each number once, in order
def Set.Spec(xs: List<&2, U32>, ys: List<&2, U32>) -> Data:
  Sigma<&2, &2, {U32s.is_strict(ys) == True{} : Bool}, _ => {Bool.and(U32s.within(xs, ys), U32s.within(ys, xs)) == True{} : Bool}>

# LAW: two sets of the numbers of one list are the same list
law set_unique:
  for +xs: List<&2, U32>
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for ha: Set.Spec(xs, a)
  for hb: Set.Spec(xs, b)
  {a == b : List<&2, U32>}

def Set.dedup.if(same: Bool, +x: U32, k: Unit -> List<&2, U32>) -> List<&2, U32>:
  match same:
    case True{}:
      k(Unit{})
    case False{}:
      Con{x, k(Unit{})}

def Set.dedup.at(+x: U32, t: List<&2, U32>, k: Unit -> List<&2, U32>) -> List<&2, U32>:
  match t:
    case Nil{}:
      [x]
    case Con{+y, _}:
      Set.dedup.if(U32.is_eq(x, y), x, k)

# a sorted list without the numbers that are the same as the next one
def Set.dedup(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      Set.dedup.at(x, t, u => Set.dedup(t))

# the set of the numbers of xs: sorted, then each number once
def Set.fast(xs: List<&2, U32>) -> List<&2, U32>:
  Set.dedup(Sort.fast(xs))

# LAW: the fast set is the set
law set_fast_meets:
  for +xs: List<&2, U32>
  Set.Spec(xs, Set.fast(xs))

# Prefix sums
# ------------

# ys is the running sums of xs from s: its first number is s + x0, as U32.add wraps, and so on
def U32s.is_sums(xs: List<&2, U32>, ys: List<&2, U32>, +s: U32) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, t}:
      +u = U32.add(s, x)
      U32.is_eq(y, u) && U32s.is_sums(r, t, u)
    case _ _:
      False{}

# ys is the prefix sums of xs: its number at the index i is the sum of the first i + 1 numbers of xs
def Sums.Spec(xs: List<&2, U32>, ys: List<&2, U32>) -> Data:
  {U32s.is_sums(xs, ys, 0) == True{} : Bool}

# LAW: two lists of the prefix sums of one list are the same list
law sums_unique:
  for +xs: List<&2, U32>
  for +a: List<&2, U32>
  for +b: List<&2, U32>
  for ha: Sums.Spec(xs, a)
  for hb: Sums.Spec(xs, b)
  {a == b : List<&2, U32>}
