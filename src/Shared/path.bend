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
