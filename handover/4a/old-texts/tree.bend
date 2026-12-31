import Base
import ../../../src/Shared/bittree.bend as Bt
import ../../../src/Targets/Wasm/Model/shared/shared/memory.bend as Mm
import ../../../src/Targets/Wasm/Model/shared/exec.bend as Ex

# main's three walks over the byte tree equal the shared ones, which the branch ran until 5e1eb90d: for all trees, all addresses and
# all depths, with no premise. low.get and low.set are the texts of BitTree.get_low_or and BitTree.set_low of 5e1eb90d

def low.get(~V: Data, ~z: V, d: Nat, k: Nat, w: Word(Nat.add(d, k)), t: Bt.BitTree<V>) -> V:
  match d:
    case 0n:
      match t:
        case Bt.BitTree.leaf{v}:
          v
        case _:
          z
    case 1n+p:
      match w:
        case WCon{bit, r}:
          match bit t:
            case False{} Bt.BitTree.node{lo, _}:
              low.get(~V, ~z, p, k, r, lo)
            case True{} Bt.BitTree.node{_, hi}:
              low.get(~V, ~z, p, k, r, hi)
            case _ _:
              z

def low.set(-V: Data, d: Nat, k: Nat, w: Word(Nat.add(d, k)), x: V, t: Bt.BitTree<V>) -> Bt.BitTree<V>:
  match d:
    case 0n:
      Bt.BitTree.leaf{x}
    case 1n+p:
      match w:
        case WCon{bit, r}:
          match bit t:
            case False{} Bt.BitTree.node{lo, hi}:
              Bt.BitTree.node{low.set(V, p, k, r, x, lo), hi}
            case True{} Bt.BitTree.node{lo, hi}:
              Bt.BitTree.node{lo, low.set(V, p, k, r, x, hi)}
            case False{} _:
              Bt.BitTree.node{low.set(V, p, k, r, x, Bt.BitTree.none{}), Bt.BitTree.none{}}
            case True{} _:
              Bt.BitTree.node{Bt.BitTree.none{}, low.set(V, p, k, r, x, Bt.BitTree.none{})}

def T() -> Data:
  Mm.Wasm.Bytes()

def lo(-a: T(), -b: T(), -c: T(), h: {a == b : T()}) -> {Bt.BitTree.node{a, c} == Bt.BitTree.node{b, c} : T()}:
  Equal.cong(T(), T(), x => Bt.BitTree.node{x, c}, a, b, h)

def hi(-a: T(), -b: T(), -c: T(), h: {a == b : T()}) -> {Bt.BitTree.node{c, a} == Bt.BitTree.node{c, b} : T()}:
  Equal.cong(T(), T(), x => Bt.BitTree.node{c, x}, a, b, h)

# LAW: a read
def get(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: T()) -> {Mm.Wasm.Bytes.get.go(d, k, w, m) == low.get(~Word(8n), ~Word.zero(8n), d, k, w, m) : Word(8n)}:
  match d w m:
    case 0n _ Bt.BitTree.none{}: {==}
    case 0n _ Bt.BitTree.leaf{_}: {==}
    case 0n _ Bt.BitTree.node{_, _}: {==}
    case 1n+p WCon{False{}, _} Bt.BitTree.none{}: {==}
    case 1n+p WCon{True{}, _} Bt.BitTree.none{}: {==}
    case 1n+p WCon{False{}, _} Bt.BitTree.leaf{_}: {==}
    case 1n+p WCon{True{}, _} Bt.BitTree.leaf{_}: {==}
    case 1n+p WCon{False{}, t} Bt.BitTree.node{a, _}: get(p, k, t, a)
    case 1n+p WCon{True{}, t} Bt.BitTree.node{_, b}: get(p, k, t, b)

# LAW: a write of a memory of 32 or 64 bits
def set(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: T(), +b: Word(8n)) -> {Mm.Wasm.Bytes.set.go(d, k, w, m, b) == low.set(Word(8n), d, k, w, b, m) : T()}:
  match d w m:
    case 0n _ _: {==}
    case 1n++p WCon{False{}, +t} Bt.BitTree.none{}: lo(Mm.Wasm.Bytes.set.go(p, k, t, Bt.BitTree.none{}, b), low.set(Word(8n), p, k, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, set(p, k, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{False{}, +t} Bt.BitTree.leaf{_}: lo(Mm.Wasm.Bytes.set.go(p, k, t, Bt.BitTree.none{}, b), low.set(Word(8n), p, k, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, set(p, k, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{False{}, +t} Bt.BitTree.node{+x, +y}: lo(Mm.Wasm.Bytes.set.go(p, k, t, x, b), low.set(Word(8n), p, k, t, b, x), y, set(p, k, t, x, b))
    case 1n++p WCon{True{}, +t} Bt.BitTree.none{}: hi(Mm.Wasm.Bytes.set.go(p, k, t, Bt.BitTree.none{}, b), low.set(Word(8n), p, k, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, set(p, k, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{True{}, +t} Bt.BitTree.leaf{_}: hi(Mm.Wasm.Bytes.set.go(p, k, t, Bt.BitTree.none{}, b), low.set(Word(8n), p, k, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, set(p, k, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{True{}, +t} Bt.BitTree.node{+x, +y}: hi(Mm.Wasm.Bytes.set.go(p, k, t, y, b), low.set(Word(8n), p, k, t, b, y), x, set(p, k, t, y, b))

# LAW: a write of exec
def exec.set(n: Nat, w: Word(n), m: T(), +b: Word(8n)) -> {Ex.Wasm.Bytes.set(n, w, m, b) == Bt.BitTree.set(Word(8n), n, w, b, m) : T()}:
  match n w m:
    case 0n _ _: {==}
    case 1n++p WCon{False{}, +t} Bt.BitTree.none{}: lo(Ex.Wasm.Bytes.set(p, t, Bt.BitTree.none{}, b), Bt.BitTree.set(Word(8n), p, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, exec.set(p, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{False{}, +t} Bt.BitTree.leaf{_}: lo(Ex.Wasm.Bytes.set(p, t, Bt.BitTree.none{}, b), Bt.BitTree.set(Word(8n), p, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, exec.set(p, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{False{}, +t} Bt.BitTree.node{+x, +y}: lo(Ex.Wasm.Bytes.set(p, t, x, b), Bt.BitTree.set(Word(8n), p, t, b, x), y, exec.set(p, t, x, b))
    case 1n++p WCon{True{}, +t} Bt.BitTree.none{}: hi(Ex.Wasm.Bytes.set(p, t, Bt.BitTree.none{}, b), Bt.BitTree.set(Word(8n), p, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, exec.set(p, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{True{}, +t} Bt.BitTree.leaf{_}: hi(Ex.Wasm.Bytes.set(p, t, Bt.BitTree.none{}, b), Bt.BitTree.set(Word(8n), p, t, b, Bt.BitTree.none{}), Bt.BitTree.none{}, exec.set(p, t, Bt.BitTree.none{}, b))
    case 1n++p WCon{True{}, +t} Bt.BitTree.node{+x, +y}: hi(Ex.Wasm.Bytes.set(p, t, y, b), Bt.BitTree.set(Word(8n), p, t, b, y), x, exec.set(p, t, y, b))
