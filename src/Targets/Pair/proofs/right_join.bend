# A pair of modules is right
# ==========================
#
# The two statements of ../right.bend, from what is left of the link and of the coordinator. The roles are right: main_here.bend, work_here.bend, roles_right.bend. pair_right.bend gives the pair.
# A function is used once, and a run of any length needs each law again. So the laws come as often as asked: when they are closed defs, a Stock is a recursion on its number.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/roles/proofs/main_here.bend as Mh
import ../../shared/roles/proofs/work_here.bend as Wh
import ../make.bend as M
import ../right.bend as R
import ./roles_right.bend as Rr
import ./pair_right.bend as Pr

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# The helper on WASM
# ------------------

# what is left for one use
def Wasm.Laws() -> Type:
  Pr.Wasm.exact() & Pr.Wasm.pair()

def Wasm.Stock(k: Nat) -> Type:
  match k:
    case 0n: Unit
    case 1n+k: Wasm.Laws() & Wasm.Stock(k)

def wasm.base(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, z: Wasm.Laws()) -> Pr.Wasm.Base(a, b, M.Book.prog(n, ds), p):
  (Rr.wasm.main(n, p, ds, read, few, a, e, Mh.main()), (Rr.wasm.helper(n, p, ds, read, few, b, h, Wh.wasm()), z))

def wasm.many(k: Nat, +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, z: Wasm.Stock(k)) -> Pr.Wasm.Many(a, b, M.Book.prog(n, ds), p, k):
  match k z:
    case 0n _: Unit{}
    case 1n+k Tuple{x, y}: (wasm.base(n, p, ds, read, few, a, b, e, h, x), wasm.many(k, n, p, ds, read, few, a, b, e, h, y))

# as often as asked, twice
def Wasm.All() -> Type:
  (@+k: Nat -> Wasm.Stock(k)) & (@+k: Nat -> Wasm.Stock(k))

def wasm.need(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, z: Wasm.All()) -> Pr.Wasm.Need(a, b, M.Book.prog(n, ds), p):
  (x, y) = z
  (wasm.many(5n, n, p, ds, read, few, a, b, e, h, x(5n)), +k => wasm.many(k, n, p, ds, read, few, a, b, e, h, y(k)))

# LAW
def wasm(z1: Wasm.All(), z2: Wasm.All(), z3: Wasm.All(), z4: Wasm.All()) -> R.Wasm.is_right():
  +n => +p => +ds => +read => +few => +m => +a => +b => +e => +h =>
    Pr.wasm(m, a, b, M.Book.prog(n, ds), p, ds, read, wasm.need(n, p, ds, read, few, a, b, e, h, z1), wasm.need(n, p, ds, read, few, a, b, e, h, z2),
      wasm.need(n, p, ds, read, few, a, b, e, h, z3), wasm.need(n, p, ds, read, few, a, b, e, h, z4))

# LAW: the same for each ordinary module w that is right for p
def wasm.any(z1: Wasm.All(), z2: Wasm.All(), z3: Wasm.All(), z4: Wasm.All()) -> R.Wasm.is_right.any():
  +n => +p => +ds => +read => +few => +w => rights => +a => +b => +e => +h =>
    Pr.wasm.any(w, a, b, M.Book.prog(n, ds), p, ds, read, wasm.need(n, p, ds, read, few, a, b, e, h, z1), wasm.need(n, p, ds, read, few, a, b, e, h, z2),
      wasm.need(n, p, ds, read, few, a, b, e, h, z3), wasm.need(n, p, ds, read, few, a, b, e, h, z4), rights)

# The helper on SPIR-V
# --------------------

# what is left for one use
def Spirv.Laws() -> Type:
  Pr.Spirv.exact() & Pr.Spirv.pair()

def Spirv.Stock(k: Nat) -> Type:
  match k:
    case 0n: Unit
    case 1n+k: Spirv.Laws() & Spirv.Stock(k)

def spirv.base(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, z: Spirv.Laws()) -> Pr.Spirv.Base(a, b, M.Book.prog(n, ds), p):
  (Rr.wasm.main(n, p, ds, read, few, a, e, Mh.main()), (Rr.spirv.helper()(n)(p)(ds)(read)(few)(b)(h)(Wh.spirv()), z))

def spirv.many(k: Nat, +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, z: Spirv.Stock(k)) -> Pr.Spirv.Many(a, b, M.Book.prog(n, ds), p, k):
  match k z:
    case 0n _: Unit{}
    case 1n+k Tuple{x, y}: (spirv.base(n, p, ds, read, few, a, b, e, h, x), spirv.many(k, n, p, ds, read, few, a, b, e, h, y))

# as often as asked, twice
def Spirv.All() -> Type:
  (@+k: Nat -> Spirv.Stock(k)) & (@+k: Nat -> Spirv.Stock(k))

def spirv.need(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}, z: Spirv.All()) -> Pr.Spirv.Need(a, b, M.Book.prog(n, ds), p):
  (x, y) = z
  (spirv.many(5n, n, p, ds, read, few, a, b, e, h, x(5n)), +k => spirv.many(k, n, p, ds, read, few, a, b, e, h, y(k)))

# LAW
def spirv(z1: Spirv.All(), z2: Spirv.All(), z3: Spirv.All(), z4: Spirv.All()) -> R.Spirv.is_right():
  +n => +p => +ds => +read => +few => +m => +a => +b => +e => +h =>
    Pr.spirv(m, a, b, M.Book.prog(n, ds), p, ds, read, spirv.need(n, p, ds, read, few, a, b, e, h, z1), spirv.need(n, p, ds, read, few, a, b, e, h, z2),
      spirv.need(n, p, ds, read, few, a, b, e, h, z3), spirv.need(n, p, ds, read, few, a, b, e, h, z4))

# LAW: the same for each ordinary module w that is right for p
def spirv.any(z1: Spirv.All(), z2: Spirv.All(), z3: Spirv.All(), z4: Spirv.All()) -> R.Spirv.is_right.any():
  +n => +p => +ds => +read => +few => +w => rights => +a => +b => +e => +h =>
    Pr.spirv.any(w, a, b, M.Book.prog(n, ds), p, ds, read, spirv.need(n, p, ds, read, few, a, b, e, h, z1), spirv.need(n, p, ds, read, few, a, b, e, h, z2),
      spirv.need(n, p, ds, read, few, a, b, e, h, z3), spirv.need(n, p, ds, read, few, a, b, e, h, z4), rights)
