import Base

# Length-indexed vectors
# ======================
#
# A vector of exactly n elements of A, index 0 first.

type Vec.Nil is Data:
  Vec.nil{}

type Vec.Con<-p: Nat, -A: Data> is Data:
  Vec.con{head: A, tail: Vec(p, A)}

def Vec(c: Nat, -A: Data) -> Data:
  match c:
    case 0n:
      Vec.Nil
    case 1n+p:
      Vec.Con<p, A>

# c copies of x
def Vec.fill(-A: Data, c: Nat, +x: A) -> Vec(c, A):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      Vec.con{x, Vec.fill(A, p, x)}

def Vec.map(~A: Data, ~B: Data, ~f: A -> B, c: Nat, xs: Vec(c, A)) -> Vec(c, B):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      match xs:
        case Vec.con{x, t}:
          Vec.con{f(x), Vec.map(~A, ~B, ~f, p, t)}

def Vec.zip(
  ~A: Data, ~B: Data, ~C: Data, ~f: A -> B -> C, c: Nat, xs: Vec(c, A), ys: Vec(c, B)
) -> Vec(c, C):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      match xs ys:
        case Vec.con{x, xt} Vec.con{y, yt}:
          Vec.con{f(x, y), Vec.zip(~A, ~B, ~C, ~f, p, xt, yt)}

def Vec.zip3(
  ~A: Data, ~B: Data, ~C: Data, ~D: Data, ~f: A -> B -> C -> D, c: Nat, xs: Vec(c, A),
  ys: Vec(c, B), zs: Vec(c, C)
) -> Vec(c, D):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      match xs ys zs:
        case Vec.con{x, xt} Vec.con{y, yt} Vec.con{z, zt}:
          Vec.con{f(x, y, z), Vec.zip3(~A, ~B, ~C, ~D, ~f, p, xt, yt, zt)}

# f of each adjacent pair: (x0, x1), (x2, x3), ...
def Vec.pairs(~A: Data, ~B: Data, ~f: A -> A -> B, c: Nat, xs: Vec(Nat.double(c), A)) -> Vec(c, B):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      match xs:
        case Vec.con{x, Vec.con{y, t}}:
          Vec.con{f(x, y), Vec.pairs(~A, ~B, ~f, p, t)}

def Vec.all.go(~A: Data, ~f: A -> Bool, c: Nat, xs: Vec(c, A), ok: Bool) -> Bool:
  match c:
    case 0n:
      ok
    case 1n+p:
      match xs ok:
        case Vec.con{_, _} False{}:
          False{}
        case Vec.con{x, t} True{}:
          Vec.all.go(~A, ~f, p, t, f(x))

def Vec.all(~A: Data, ~f: A -> Bool, c: Nat, xs: Vec(c, A)) -> Bool:
  Vec.all.go(~A, ~f, c, xs, True{})

def Vec.any.go(~A: Data, ~f: A -> Bool, c: Nat, xs: Vec(c, A), hit: Bool) -> Bool:
  match c:
    case 0n:
      hit
    case 1n+p:
      match xs hit:
        case Vec.con{_, _} True{}:
          True{}
        case Vec.con{x, t} False{}:
          Vec.any.go(~A, ~f, p, t, f(x))

def Vec.any(~A: Data, ~f: A -> Bool, c: Nat, xs: Vec(c, A)) -> Bool:
  Vec.any.go(~A, ~f, c, xs, False{})

def Vec.fold(~A: Data, ~B: Data, ~f: A -> B -> B, c: Nat, xs: Vec(c, A), z: B) -> B:
  match c:
    case 0n:
      z
    case 1n+p:
      match xs:
        case Vec.con{x, t}:
          f(x, Vec.fold(~A, ~B, ~f, p, t, z))

# element i; d when i >= c
def Vec.get(-A: Data, c: Nat, xs: Vec(c, A), i: Nat, d: A) -> A:
  match c:
    case 0n:
      d
    case 1n+p:
      match xs i:
        case Vec.con{x, _} 0n:
          x
        case Vec.con{_, t} 1n+j:
          Vec.get(A, p, t, j, d)

# xs with element i set to x; unchanged when i >= c
def Vec.set(-A: Data, c: Nat, xs: Vec(c, A), i: Nat, x: A) -> Vec(c, A):
  match c:
    case 0n:
      xs
    case 1n+p:
      match xs i:
        case Vec.con{_, t} 0n:
          Vec.con{x, t}
        case Vec.con{h, t} 1n+j:
          Vec.con{h, Vec.set(A, p, t, j, x)}

def Vec.append(-A: Data, c: Nat, d: Nat, xs: Vec(c, A), ys: Vec(d, A)) -> Vec(Nat.add(c, d), A):
  match c:
    case 0n:
      ys
    case 1n+p:
      match xs:
        case Vec.con{x, t}:
          Vec.con{x, Vec.append(A, p, d, t, ys)}

# the first c elements
def Vec.low(-A: Data, c: Nat, d: Nat, xs: Vec(Nat.add(c, d), A)) -> Vec(c, A):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      match xs:
        case Vec.con{x, t}:
          Vec.con{x, Vec.low(A, p, d, t)}

# the elements after the first c
def Vec.high(-A: Data, c: Nat, d: Nat, xs: Vec(Nat.add(c, d), A)) -> Vec(d, A):
  match c:
    case 0n:
      xs
    case 1n+p:
      match xs:
        case Vec.con{_, t}:
          Vec.high(A, p, d, t)

# the first c items of xs, padded with d when xs runs out
def Vec.from_list(-A: Data, c: Nat, xs: List<&2, A>, +d: A) -> Vec(c, A):
  match c:
    case 0n:
      Vec.nil{}
    case 1n+p:
      match xs:
        case Nil{}:
          Vec.con{d, Vec.from_list(A, p, Nil{}, d)}
        case Con{x, t}:
          Vec.con{x, Vec.from_list(A, p, t, d)}

def Vec.to_list(-A: Data, c: Nat, xs: Vec(c, A)) -> List<&2, A>:
  match c:
    case 0n:
      Nil{}
    case 1n+p:
      match xs:
        case Vec.con{x, t}:
          Con{x, Vec.to_list(A, p, t)}

# pack c Booleans into a Word(c), index 0 lowest
def Vec.to_word(c: Nat, bs: Vec(c, Bool)) -> Word(c):
  match c:
    case 0n:
      WNil{}
    case 1n+p:
      match bs:
        case Vec.con{b, t}:
          WCon{b, Vec.to_word(p, t)}

def Vec.from_word(c: Nat, w: Word(c)) -> Vec(c, Bool):
  match c w:
    case 0n WNil{}:
      Vec.nil{}
    case 1n+p WCon{b, t}:
      Vec.con{b, Vec.from_word(p, t)}
