import Base

# Limits on the work and the code size of the optimizer.

type Inline is Data:
  Inline{body: Nat, term: Nat, recursive: Nat, recursive_term: Nat}

type Template is Data:
  Template{names: Nat, visits: Nat, read: Nat, memos: Nat}

type Calls is Data:
  Calls{literal: Nat, copy: Nat, frames: Nat, jump: Nat, closed: Nat, short: Nat}

type Search is Data:
  Search{held: Nat, data: Nat, closure: Nat, row: Nat, node: Nat, arm: Nat}

type Budget is Data:
  Budget{block: Nat, recall: Nat, guess: Nat, cases: Nat}

type Cost is Data:
  Cost{growth: Nat, growth_rate: Nat, acts: Nat, act_rate: Nat}

type Limits is Data:
  Limits{inline: Inline, template: Template, calls: Calls, search: Search, budget: Budget, cost: Cost, scope: Nat, join: Nat}
