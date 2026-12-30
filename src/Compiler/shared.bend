import Base

# Limits on the work and the code size of the optimizer.

def Count() -> Data:
  Sigma<&2, &2, Nat, n => Word(n)>

def Count.bit(b: Bool, c: Count()) -> Count():
  match b c:
    case False{} Tuple{0n, _}:
      (0n, WNil{})
    case x Tuple{n, w}:
      (1n+n, WCon{x, w})

# Keep every bit up to the highest one, including all lower zeros.
def Count.bits(n: Nat, w: Word(n)) -> Count():
  match n w:
    case 0n WNil{}:
      (0n, WNil{})
    case 1n+p WCon{b, t}:
      Count.bit(b, Count.bits(p, t))

def Count.of(x: U32) -> Count():
  match x:
    case U32{w}:
      Count.bits(32n, w)

type Inline is Data:
  Inline{body: Count(), term: Count(), recursive: Count(), recursive_term: Count()}

type Template is Data:
  Template{names: Count(), visits: Count(), read: Count(), memos: Count()}

type Calls is Data:
  Calls{literal: Count(), copy: Count(), frames: Count(), jump: Count(), closed: Count(), short: Count()}

type Search is Data:
  Search{held: Count(), data: Count(), closure: Count(), row: Count(), node: Count(), arm: Count()}

type Budget is Data:
  Budget{block: Count(), recall: Count(), guess: Count(), cases: Count()}

type Cost is Data:
  Cost{growth: Count(), growth_rate: Count(), acts: Count(), act_rate: Count()}

type Limits is Data:
  Limits{inline: Inline, template: Template, calls: Calls, search: Search, budget: Budget, cost: Cost, scope: Count(), join: Count()}

def Count.value(c: Count()) -> Nat:
  match c:
    case Tuple{n, w}:
      Word.to_nat(n, w)

# Project a single count at compile time so only its value goes into the program.
def limit(~c: Count()) -> Nat:
  Count.value(c)
