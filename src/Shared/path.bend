import Base

# Binary tree paths
# =================
#
# A path from the root of a binary tree (here, lo, hi). Zero-overhead 3-way
# encoding with no inner Bool allocation per step.

type Path is Data:
  Path.here{}
  Path.lo{p: Path}
  Path.hi{p: Path}

def Path.step(hi: Bool, p: Path) -> Path:
  match hi:
    case False{}:
      Path.lo{p}
    case True{}:
      Path.hi{p}

# lazy branch: Path.lo when lo is True, else Path.hi
def Path.pick(lo: Bool, f: Unit -> Path, g: Unit -> Path) -> Path:
  match lo:
    case True{}:
      Path.lo{f(Unit{})}
    case False{}:
      Path.hi{g(Unit{})}

def Path.is_eq(a: Path, b: Path) -> Bool:
  match a b:
    case Path.here{} Path.here{}:
      True{}
    case Path.lo{p} Path.lo{q}:
      Path.is_eq(p, q)
    case Path.hi{p} Path.hi{q}:
      Path.is_eq(p, q)
    case _ _:
      False{}

def Path.rev.go(p: Path, acc: Path) -> Path:
  match p:
    case Path.here{}:
      acc
    case Path.lo{q}:
      Path.rev.go(q, Path.lo{acc})
    case Path.hi{q}:
      Path.rev.go(q, Path.hi{acc})

def Path.rev(p: Path) -> Path:
  Path.rev.go(p, Path.here{})

def Path.append(a: Path, b: Path) -> Path:
  match a:
    case Path.here{}:
      b
    case Path.lo{p}:
      Path.lo{Path.append(p, b)}
    case Path.hi{p}:
      Path.hi{Path.append(p, b)}

def Path.depth(p: Path) -> Nat:
  match p:
    case Path.here{}:
      0n
    case Path.lo{q}:
      1n+Path.depth(q)
    case Path.hi{q}:
      1n+Path.depth(q)

# path from the bits of a fixed-width word, lowest bit first
def Path.from_word(d: Nat, w: Word(d)) -> Path:
  match d w:
    case 0n WNil{}:
      Path.here{}
    case 1n+p WCon{False{}, r}:
      Path.lo{Path.from_word(p, r)}
    case 1n+p WCon{True{}, r}:
      Path.hi{Path.from_word(p, r)}

def Path.to_bools(p: Path) -> List<&2, Bool>:
  match p:
    case Path.here{}:
      Nil{}
    case Path.lo{q}:
      Con{False{}, Path.to_bools(q)}
    case Path.hi{q}:
      Con{True{}, Path.to_bools(q)}

def Path.from_bools(bs: List<&2, Bool>) -> Path:
  match bs:
    case Nil{}:
      Path.here{}
    case Con{False{}, r}:
      Path.lo{Path.from_bools(r)}
    case Con{True{}, r}:
      Path.hi{Path.from_bools(r)}
