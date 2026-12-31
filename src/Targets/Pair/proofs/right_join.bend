# A pair of modules is right
# ==========================
#
# The two statements of ../right.bend, from what is left of the roles and of the link: roles_right.bend gives the roles, pair_right.bend the pair.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/roles/proofs/steps.bend as Sp
import ../../Wasm/tuning.bend as Wt
import ../../Spirv/tuning.bend as St
import ../make.bend as M
import ../right.bend as R
import ./roles_right.bend as Rr
import ./pair_right.bend as Pr

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# The helper on WASM
# ------------------

def wasm.base(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~Wt.layout(), ~Wt.limits()), ~exact: Pr.Wasm.exact(), ~pair: Pr.Wasm.pair(),
  +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Wasm.Base(a, b, M.Book.prog(n, ds), p):
  (Rr.wasm.main(n, p, ds, read, few, a, e, main), (Rr.wasm.helper(n, p, ds, read, few, b, h, work), (exact, pair)))

def wasm.many(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~Wt.layout(), ~Wt.limits()), ~exact: Pr.Wasm.exact(), ~pair: Pr.Wasm.pair(),
  k: Nat, +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Wasm.Many(a, b, M.Book.prog(n, ds), p, k):
  match k:
    case 0n: Unit{}
    case 1n+k: (wasm.base(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h), wasm.many(~main, ~work, ~exact, ~pair, k, n, p, ds, read, few, a, b, e, h))

def wasm.need(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~Wt.layout(), ~Wt.limits()), ~exact: Pr.Wasm.exact(), ~pair: Pr.Wasm.pair(),
  +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Wasm.Need(a, b, M.Book.prog(n, ds), p):
  (wasm.many(~main, ~work, ~exact, ~pair, 5n, n, p, ds, read, few, a, b, e, h), +k => wasm.many(~main, ~work, ~exact, ~pair, k, n, p, ds, read, few, a, b, e, h))

# LAW
def wasm(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~Wt.layout(), ~Wt.limits()), ~exact: Pr.Wasm.exact(), ~pair: Pr.Wasm.pair()) -> R.Wasm.is_right():
  +n => +p => +ds => +read => +few => +m => +a => +b => +e => +h =>
    Pr.wasm(m, a, b, M.Book.prog(n, ds), p, ds, read, wasm.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h), wasm.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h),
      wasm.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h), wasm.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h))

# The helper on SPIR-V
# --------------------

def spirv.base(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~St.layout(), ~St.limits()), ~exact: Pr.Spirv.exact(), ~pair: Pr.Spirv.pair(),
  +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Spirv.Base(a, b, M.Book.prog(n, ds), p):
  (Rr.wasm.main(n, p, ds, read, few, a, e, main), (Rr.spirv.helper()(n)(p)(ds)(read)(few)(b)(h)(work), (exact, pair)))

def spirv.many(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~St.layout(), ~St.limits()), ~exact: Pr.Spirv.exact(), ~pair: Pr.Spirv.pair(),
  k: Nat, +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Spirv.Many(a, b, M.Book.prog(n, ds), p, k):
  match k:
    case 0n: Unit{}
    case 1n+k: (spirv.base(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h), spirv.many(~main, ~work, ~exact, ~pair, k, n, p, ds, read, few, a, b, e, h))

def spirv.need(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~St.layout(), ~St.limits()), ~exact: Pr.Spirv.exact(), ~pair: Pr.Spirv.pair(),
  +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Spirv.Need(a, b, M.Book.prog(n, ds), p):
  (spirv.many(~main, ~work, ~exact, ~pair, 5n, n, p, ds, read, few, a, b, e, h), +k => spirv.many(~main, ~work, ~exact, ~pair, k, n, p, ds, read, few, a, b, e, h))

# LAW
def spirv(~main: Sp.Main.law(~Wt.layout(), ~Wt.limits()), ~work: Sp.Work.law(~St.layout(), ~St.limits()), ~exact: Pr.Spirv.exact(), ~pair: Pr.Spirv.pair()) -> R.Spirv.is_right():
  +n => +p => +ds => +read => +few => +m => +a => +b => +e => +h =>
    Pr.spirv(m, a, b, M.Book.prog(n, ds), p, ds, read, spirv.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h), spirv.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h),
      spirv.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h), spirv.need(~main, ~work, ~exact, ~pair, n, p, ds, read, few, a, b, e, h))
