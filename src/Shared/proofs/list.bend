import Base
import ./kit.bend as K

# List and split/join (F(a ++ b)) laws
# ====================================

def len.snoc(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.length(&2, A, List.append(&2, A, xs, [x])) == 1n+List.length(&2, A, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, List.append(&2, A, r, [x])), 1n+List.length(&2, A, r), len.snoc(A, r, x))

def snoc.len(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.length(&2, A, List.append(&2, A, xs, [x])) == 1n+List.length(&2, A, xs) : Nat}:
  len.snoc(A, xs, x)

def rev.len(-A: Data, +xs: List<&2, A>) ->
  {List.length(&2, A, List.reverse(&2, A, xs)) == List.length(&2, A, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, A, List.reverse.go(&2, A, xs, Nil{})), Nat.add(List.length(&2, A, xs), 0n), List.length(&2, A, xs),
    K.rev.len(A, xs, Nil{}), K.add.zero(List.length(&2, A, xs)))

def get.app.at(-A: Data, pre: List<&2, A>, +d: A, +rest: List<&2, A>) ->
  {List.get(&2, A, List.append(&2, A, pre, Con{d, rest}), List.length(&2, A, pre)) == Some{d} : Maybe<&2, A>}:
  match pre:
    case Nil{}:
      {==}
    case Con{_, r}:
      get.app.at(A, r, d, rest)

# Index bounds are independent of the type of the entries.
def get.bound(-A: Data, xs: List<&2, A>, i: Nat) ->
  {Nat.is_lt(i, List.length(&2, A, xs)) == Maybe.is_some(&2, A, List.get(&2, A, xs, i)) : Bool}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+_: {==}
    case Con{_, _} 0n: {==}
    case Con{_, rest} 1n+j: get.bound(A, rest, j)

def get.lt(-A: Data, +xs: List<&2, A>, +i: Nat, -x: A, h: {List.get(&2, A, xs, i) == Some{x} : Maybe<&2, A>}) ->
  {Nat.is_lt(i, List.length(&2, A, xs)) == True{} : Bool}:
  %h : {Nat.is_lt(i, List.length(&2, A, xs)) == Maybe.is_some(&2, A, _) : Bool}
  get.bound(A, xs, i)

def get.past(-A: Data, +xs: List<&2, A>, +i: Nat, h: {List.get(&2, A, xs, i) == None{} : Maybe<&2, A>}) ->
  {Nat.is_lt(i, List.length(&2, A, xs)) == False{} : Bool}:
  %h : {Nat.is_lt(i, List.length(&2, A, xs)) == Maybe.is_some(&2, A, _) : Bool}
  get.bound(A, xs, i)

def get.none(-A: Data, xs: List<&2, A>, u: Nat, h: {Nat.is_le(List.length(&2, A, xs), u) == True{} : Bool}) -> {List.get(&2, A, xs, u) == None{} : Maybe<&2, A>}:
  match xs u:
    case Nil{} _:
      {==}
    case Con{x, rest} 0n:
      K.ff({Some{x} == None{} : Maybe<&2, A>}, h)
    case Con{_, rest} 1n+v:
      get.none(A, rest, v, h)
# The first entry in the accumulator follows all entries being reversed.
def get.rev.at(-A: Data, +xs: List<&2, A>, +x: A, +rest: List<&2, A>) ->
  {List.get(&2, A, List.reverse.go(&2, A, xs, Con{x, rest}), List.length(&2, A, xs)) == Some{x} : Maybe<&2, A>}:
  %K.rev.app(A, xs, Nil{}, Con{x, rest}) : {List.get(&2, A, _, List.length(&2, A, xs)) == Some{x} : Maybe<&2, A>}
  %rev.len(A, xs) : {List.get(&2, A, List.append(&2, A, List.reverse(&2, A, xs), Con{x, rest}), _) == Some{x} : Maybe<&2, A>}
  get.app.at(A, List.reverse(&2, A, xs), x, rest)
