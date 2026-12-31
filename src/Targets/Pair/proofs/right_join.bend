# A pair of modules is right
# ==========================
#
# The statements of ../right.bend, with no premise left about a proof. The roles are right: roles_right.bend with main_here.bend and work_here.bend. Their pair is a role: link/pair_main.bend. The
# coordinator does what the pair says: top_proof.bend. pair_right.bend puts these together.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/roles/proofs/main_here.bend as Mh
import ../../shared/roles/proofs/work_here.bend as Wh
import ../make.bend as M
import ../right.bend as R
import ../../shared/reach.bend as R0
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wo
import ../../Spirv/spec.bend as Ss
import ../../Spirv/Model/impl.bend as S
import ../../Spirv/Model/host.bend as Sh
import ../../Spirv/proofs/role_goes.bend as Sg
import ../names.bend as Na
import ../instances.bend as I
import ./link/pair_main.bend as Pm
import ./top_proof.bend as Tp
import ./roles_right.bend as Rr
import ./pair_right.bend as Pr

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# The helper on WASM
# ------------------

# the pair is a right role
def wasm.pair() -> Pr.Wasm.pair():
  Pm.role(~W.Wasm.Engine, ~W.Wasm.Engine, ~Word(64n), ~Word(64n), ~Wo.Wasm.Resident, ~Wo.Wasm.Resident, ~Wo.Wasm.read, ~Wo.Wasm.read, ~Wo.Wasm.drive, ~Wo.Wasm.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Ws.Engine.pages, ~Ws.Engine.pages, ~Wo.Wasm.resident, ~Wo.Wasm.resident, ~Na.Prog.names)

# the coordinator does what the pair says
def wasm.exact() -> Pr.Wasm.exact():
  Tp.exact(~W.Wasm.Engine, ~W.Wasm.Engine, ~Word(64n), ~Word(64n), ~Wo.Wasm.Resident, ~Wo.Wasm.Resident, ~Ws.Engine.pages, ~Ws.Engine.pages, ~Wo.Wasm.resident, ~Wo.Wasm.resident, ~Wo.Wasm.read, ~Wo.Wasm.read, ~Wo.Wasm.drive, ~Wo.Wasm.drive, ~Na.Prog.names, ~(f => x => I.X.wasm{f, x}), ~(f => x => I.X.wasm{f, x}), ~Pr.Wasm.into.main(), ~Pr.Wasm.into.helper())

def wasm.base(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Wasm.Base(a, b, M.Book.prog(n, ds), p):
  (Rr.wasm.main(n, p, ds, read, few, a, e, Mh.main()), (Rr.wasm.helper(n, p, ds, read, few, b, h, Wh.wasm()), (wasm.exact(), wasm.pair())))

# a function is used once, so they come k times
def wasm.many(k: Nat, +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Wasm.Many(a, b, M.Book.prog(n, ds), p, k):
  match k:
    case 0n: Unit{}
    case 1n+k: (wasm.base(n, p, ds, read, few, a, b, e, h), wasm.many(k, n, p, ds, read, few, a, b, e, h))

def wasm.need(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Wasm.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Wasm.Need(a, b, M.Book.prog(n, ds), p):
  (wasm.many(5n, n, p, ds, read, few, a, b, e, h), +k => wasm.many(k, n, p, ds, read, few, a, b, e, h))

# LAW: with the ordinary module that our builder makes
def wasm() -> R.Wasm.is_right():
  +n => +p => +ds => +read => +few => +m => +a => +b => +e => +h =>
    Pr.wasm(m, a, b, M.Book.prog(n, ds), p, ds, read, wasm.need(n, p, ds, read, few, a, b, e, h), wasm.need(n, p, ds, read, few, a, b, e, h), wasm.need(n, p, ds, read, few, a, b, e, h), wasm.need(n, p, ds, read, few, a, b, e, h))

# LAW: with each ordinary module w that is right for p
def wasm.any() -> R.Wasm.is_right.any():
  +n => +p => +ds => +read => +few => +w => rights => +a => +b => +e => +h =>
    Pr.wasm.any(w, a, b, M.Book.prog(n, ds), p, ds, read, wasm.need(n, p, ds, read, few, a, b, e, h), wasm.need(n, p, ds, read, few, a, b, e, h), wasm.need(n, p, ds, read, few, a, b, e, h), wasm.need(n, p, ds, read, few, a, b, e, h), rights)

# The helper on SPIR-V
# --------------------

# the pair is a right role
def spirv.pair() -> Pr.Spirv.pair():
  Pm.role(~W.Wasm.Engine, ~S.Spirv.Driver, ~Word(64n), ~Ss.Size, ~Wo.Wasm.Resident, ~Sh.Spirv.Resident, ~Wo.Wasm.read, ~Sh.Spirv.read, ~Wo.Wasm.drive, ~Sg.drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~Ws.Engine.pages, ~Ss.Size.of, ~Wo.Wasm.resident, ~Sh.Spirv.resident, ~Na.Prog.names)

# the coordinator does what the pair says
def spirv.exact() -> Pr.Spirv.exact():
  Tp.exact(~W.Wasm.Engine, ~S.Spirv.Driver, ~Word(64n), ~Ss.Size, ~Wo.Wasm.Resident, ~Sh.Spirv.Resident, ~Ws.Engine.pages, ~Ss.Size.of, ~Wo.Wasm.resident, ~Sh.Spirv.resident, ~Wo.Wasm.read, ~Sh.Spirv.read, ~Wo.Wasm.drive, ~Sg.drive, ~Na.Prog.names, ~(f => x => I.X.wasm{f, x}), ~(f => x => I.X.spirv{f, x}), ~Pr.Spirv.into.main(), ~Pr.Spirv.into.helper())

def spirv.base(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Spirv.Base(a, b, M.Book.prog(n, ds), p):
  (Rr.wasm.main(n, p, ds, read, few, a, e, Mh.main()), (Rr.spirv.helper()(n)(p)(ds)(read)(few)(b)(h)(Wh.spirv()), (spirv.exact(), spirv.pair())))

# a function is used once, so they come k times
def spirv.many(k: Nat, +n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Spirv.Many(a, b, M.Book.prog(n, ds), p, k):
  match k:
    case 0n: Unit{}
    case 1n+k: (spirv.base(n, p, ds, read, few, a, b, e, h), spirv.many(k, n, p, ds, read, few, a, b, e, h))

def spirv.need(+n: Nat, +p: T.Bytes(), +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}, +a: T.Bytes(), +b: T.Bytes(),
  +e: {M.Wasm.main(M.Book.prog(n, ds)) == Some{a} : MB()}, +h: {M.Spirv.helper(M.Book.prog(n, ds)) == Some{b} : MB()}) -> Pr.Spirv.Need(a, b, M.Book.prog(n, ds), p):
  (spirv.many(5n, n, p, ds, read, few, a, b, e, h), +k => spirv.many(k, n, p, ds, read, few, a, b, e, h))

# LAW: with the ordinary module that our builder makes
def spirv() -> R.Spirv.is_right():
  +n => +p => +ds => +read => +few => +m => +a => +b => +e => +h =>
    Pr.spirv(m, a, b, M.Book.prog(n, ds), p, ds, read, spirv.need(n, p, ds, read, few, a, b, e, h), spirv.need(n, p, ds, read, few, a, b, e, h), spirv.need(n, p, ds, read, few, a, b, e, h), spirv.need(n, p, ds, read, few, a, b, e, h))

# LAW: with each ordinary module w that is right for p
def spirv.any() -> R.Spirv.is_right.any():
  +n => +p => +ds => +read => +few => +w => rights => +a => +b => +e => +h =>
    Pr.spirv.any(w, a, b, M.Book.prog(n, ds), p, ds, read, spirv.need(n, p, ds, read, few, a, b, e, h), spirv.need(n, p, ds, read, few, a, b, e, h), spirv.need(n, p, ds, read, few, a, b, e, h), spirv.need(n, p, ds, read, few, a, b, e, h), rights)
