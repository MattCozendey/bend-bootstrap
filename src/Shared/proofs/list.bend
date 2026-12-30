import Base
import ./kit.bend as K

# List and split/join (F(a ++ b)) laws
# ====================================

def app.nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  K.app.nil(A, xs)

def app.assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  K.app.assoc(A, xs, ys, zs)

def len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  K.len.app(A, xs, ys)

def len.snoc(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.length(&2, A, List.append(&2, A, xs, [x])) == 1n+List.length(&2, A, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, A, List.append(&2, A, r, [x])), 1n+List.length(&2, A, r), len.snoc(A, r, x))

def append.len(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  K.len.app(A, xs, ys)

def snoc.len(-A: Data, xs: List<&2, A>, +x: A) ->
  {List.length(&2, A, List.append(&2, A, xs, [x])) == 1n+List.length(&2, A, xs) : Nat}:
  len.snoc(A, xs, x)

def rev.go.len(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.reverse.go(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  K.rev.len(A, xs, ys)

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

def take.zero(-A: Data, ys: List<&2, A>) -> {List.take(&2, A, ys, 0n) == Nil{} : List<&2, A>}:
  K.take.zero(A, ys)

def take.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.take(&2, A, List.append(&2, A, xs, ys), List.length(&2, A, xs)) == xs : List<&2, A>}:
  K.take.app(A, xs, ys)

def drop.zero(-A: Data, ys: List<&2, A>) -> {List.drop(&2, A, ys, 0n) == ys : List<&2, A>}:
  K.drop.zero(A, ys)

def drop.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.drop(&2, A, List.append(&2, A, xs, ys), List.length(&2, A, xs)) == ys : List<&2, A>}:
  K.drop.app(A, xs, ys)

# Generic split/join for any function F that threads state left-to-right over a list:
#   F(c, [], s) = s
#   F(c, x :: r, s) = F(c, r, step(c, x, s))
def foldl.app(~A: Data, ~S: Data, ~C: Data, ~F: C -> List<&2, A> -> S -> S, ~step: C -> A -> S -> S,
  ~fcon: @+c: C -> @+x: A -> @+r: List<&2, A> -> @+s: S -> {F(c, Con{x, r}, s) == F(c, r, step(c, x, s)) : S},
  fnil: @+c: C -> @+s: S -> {F(c, Nil{}, s) == s : S},
  +c: C, xs: List<&2, A>, +ys: List<&2, A>, +s: S) ->
  {F(c, List.append(&2, A, xs, ys), s) == F(c, ys, F(c, xs, s)) : S}:
  match xs:
    case Nil{}:
      %Equal.sym(S, F(c, Nil{}, s), s, fnil(c, s)) : {F(c, ys, s) == F(c, ys, _) : S}
      {==}
    case Con{+x, +r}:
      %Equal.sym(S, F(c, Con{x, List.append(&2, A, r, ys)}, s), F(c, List.append(&2, A, r, ys), step(c, x, s)), fcon(c, x, List.append(&2, A, r, ys), s)) : {_ == F(c, ys, F(c, Con{x, r}, s)) : S}
      %Equal.sym(S, F(c, Con{x, r}, s), F(c, r, step(c, x, s)), fcon(c, x, r, s)) : {F(c, List.append(&2, A, r, ys), step(c, x, s)) == F(c, ys, _) : S}
      foldl.app(~A, ~S, ~C, ~F, ~step, ~fcon, fnil, c, r, ys, step(c, x, s))

# Generic split/join for any right-homomorphism F into a monoid (op, z):
#   F(c, []) = z
#   F(c, x :: r) = op(f(c, x), F(c, r))
def foldr.app(~A: Data, ~B: Data, ~C: Data, ~F: C -> List<&2, A> -> B, ~f: C -> A -> B, ~op: B -> B -> B, ~z: B,
  ~fnil: @+c: C -> {F(c, Nil{}) == z : B},
  ~fcon: @+c: C -> @+x: A -> @+r: List<&2, A> -> {F(c, Con{x, r}) == op(f(c, x), F(c, r)) : B},
  ~assoc: @+a: B -> @+b: B -> @+c0: B -> {op(op(a, b), c0) == op(a, op(b, c0)) : B},
  id_l: @+b: B -> {op(z, b) == b : B},
  +c: C, xs: List<&2, A>, +ys: List<&2, A>) ->
  {F(c, List.append(&2, A, xs, ys)) == op(F(c, xs), F(c, ys)) : B}:
  match xs:
    case Nil{}:
      %Equal.sym(B, F(c, Nil{}), z, fnil(c)) : {F(c, ys) == op(_, F(c, ys)) : B}
      Equal.sym(B, op(z, F(c, ys)), F(c, ys), id_l(F(c, ys)))
    case Con{+x, +r}:
      %Equal.sym(B, F(c, Con{x, List.append(&2, A, r, ys)}), op(f(c, x), F(c, List.append(&2, A, r, ys))), fcon(c, x, List.append(&2, A, r, ys))) : {_ == op(F(c, Con{x, r}), F(c, ys)) : B}
      %Equal.sym(B, F(c, Con{x, r}), op(f(c, x), F(c, r)), fcon(c, x, r)) : {op(f(c, x), F(c, List.append(&2, A, r, ys))) == op(_, F(c, ys)) : B}
      %Equal.sym(B, op(op(f(c, x), F(c, r)), F(c, ys)), op(f(c, x), op(F(c, r), F(c, ys))), assoc(f(c, x), F(c, r), F(c, ys))) : {op(f(c, x), F(c, List.append(&2, A, r, ys))) == _ : B}
      Equal.cong(B, B, u => op(f(c, x), u), F(c, List.append(&2, A, r, ys)), op(F(c, r), F(c, ys)),
        foldr.app(~A, ~B, ~C, ~F, ~f, ~op, ~z, ~fnil, ~fcon, ~assoc, id_l, c, r, ys))
