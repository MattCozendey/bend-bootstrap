# The program that the compiler for many lanes makes of a book, on one lane
# ==========================================================================
#
# lanes_front.bend: the linker gets the bodies of the source of a program of the book. lanes_session.bend: what the linker makes of the bodies of a source
# does what the source says in Native. Here both are one law.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/fronts.bend as Fr
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/ops_prim.bend as Op
import ../group.bend as Bg
import ./lanes_bodies.bend as Lb
import ./lanes_homes.bend as Lh
import ./lanes_marks_host.bend as Ho
import ./lanes_front.bend as Lf
import ./lanes_linked.bend as Lk
import ./lanes_session.bend as Se

# The program
# -----------

# the functions of the runtime for many lanes, as Own.funs of ../group.bend gives them
def Rts() -> List<&2, Nt.Fun>:
  Rl.Runtime.funs(Bg.Layout())

def Bodies(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Cd.Body>:
  Bg.Book.bodies(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))

# what the linker gets, and whether the program has the machine for many lanes
def Got(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Cd.Body>:
  Bg.Bodies.bulk(Bodies(rt, n, ds))

def Many(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Bool:
  Bool.and(Bg.Bodies.fork(Bodies(rt, n, ds)), Nat.is_le(Lk.Top(Got(rt, n, ds)), 256n))

# the marks of the program with the homes hs. The first one only says that there are marks
def Marks(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) -> Re.Marks():
  Con{Re.Mark.at{Nt.Fn.rt{0n}}, Lb.Homes.marks(Lf.Plain(rt, n, ds, hs))}

# PREMISE: the source of each program of the book is a valid program. os: the names that is_valid may meet
def Valid(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +os: List<&2, Nat>) -> Type:
  @+hs: List<&2, Nt.Home> -> Bp.Homes.are_ok(~Tune.limits(), n, ds, hs) -> {Va.Program.is_valid(True{}, Se.Prog(Lf.Source(rt, n, ds, hs)), os) == True{} : Bool}

# The bodies
# ----------

# LEMMA: the linker gets the bodies of the source, as lanes_session.bend asks it
def of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +forks: Bool, +r: Lh.T(Lh.Funs.are_of(rt, Nt.Home.rt{})), +ok: Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
  f: Fr.Fronts(Ly.Bodies.at(Lk.Nums(Got(rt, n, ds), forks, Marks(rt, n, ds, hs)), Lb.Homes.plain(Lf.Plain(rt, n, ds, hs))), Got(rt, n, ds))) -> Se.Of(Lf.Source(rt, n, ds, hs), Got(rt, n, ds), forks, Marks(rt, n, ds, hs)):
  +bs = Got(rt, n, ds)
  %Lf.source(rt, n, ds, hs, Lk.Places(bs, forks), Lk.Labels(bs, forks), Nt.Fn.rt{0n}, Lb.Homes.marks(Lf.Plain(rt, n, ds, hs)), r, ok) : Fr.Fronts(Ly.Bodies.at(Lk.Nums(bs, forks, Marks(rt, n, ds, hs)), _), bs)
  f

# The run
# -------

def valid.host(+p: Nt.Program, +os: List<&2, Nat>, +ms: Re.Marks(), h: {Re.Marks.has_host(ms) == True{} : Bool}, v: {Va.Program.is_valid(True{}, p, os) == True{} : Bool}) -> {Va.Program.is_valid(Re.Marks.has_host(ms), p, os) == True{} : Bool}:
  %Equal.sym(Bool, Re.Marks.has_host(ms), True{}, h) : {Va.Program.is_valid(_, p, os) == True{} : Bool}
  v

# hs is a program of the book, and the code does what its source says in Native, or has no memory for its start
def Does(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +forks: Bool, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
    Se.Runs(Lf.Source(rt, n, ds, hs), Got(rt, n, ds), forks, Marks(rt, n, ds, hs), code, nf, rounds, grows, i, qs, most))>

def does.of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +os: List<&2, Nat>, +forks: Bool, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32,
  +r: Lh.T(Lh.Funs.are_of(rt, Nt.Home.rt{})), valid: Valid(rt, n, ds, os), +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +e: Lk.Coded(Got(rt, n, ds), forks, code), w: Lf.Linked(rt, n, ds, Lk.Places(Got(rt, n, ds), forks), Lk.Labels(Got(rt, n, ds), forks), Nt.Fn.rt{0n})) ->
  Does(rt, n, ds, forks, code, nf, rounds, grows, i, qs, most):
  (+hs, (+ok, f)) = w
  (hs, (ok, Se.runs(Lf.Source(rt, n, ds, hs), os, Got(rt, n, ds), forks, Marks(rt, n, ds, hs), nf, rounds, grows, i, qs, most, code, Ho.homes(Lf.Plain(rt, n, ds, hs)), hm, valid.host(Se.Prog(Lf.Source(rt, n, ds, hs)), os, Marks(rt, n, ds, hs), Ho.homes(Lf.Plain(rt, n, ds, hs)), valid(hs)(ok)), of(rt, n, ds, hs, forks, r, ok, f), e)))

def does(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +os: List<&2, Nat>, +forks: Bool, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32,
  +r: Lh.T(Lh.Funs.are_of(rt, Nt.Home.rt{})), valid: Valid(rt, n, ds, os), +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +e: Lk.Coded(Got(rt, n, ds), forks, code)) -> Does(rt, n, ds, forks, code, nf, rounds, grows, i, qs, most):
  does.of(rt, n, ds, os, forks, code, nf, rounds, grows, i, qs, most, r, valid, hm, e, Lf.linked(rt, n, ds, Lk.Places(Got(rt, n, ds), forks), Lk.Labels(Got(rt, n, ds), forks), Nt.Fn.rt{0n}, r))

def bytes.of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +lim: U32, +out: List<&2, Word(8n)>,
  h: Sigma<&2, &2, List<&2, U32>, code => K.P2({Bg.Program.code(Got(rt, n, ds), Many(rt, n, ds), Lk.Top(Got(rt, n, ds)), lim) == Some{code} : Maybe<&2, List<&2, U32>>}, {Bg.Modules.bytes(Many(rt, n, ds), code) == out : List<&2, Word(8n)>})>) ->
  Sigma<&2, &2, List<&2, U32>, code => K.P2(Lk.Coded(Got(rt, n, ds), Many(rt, n, ds), code), {Bg.Modules.bytes(Many(rt, n, ds), code) == out : List<&2, Word(8n)>})>:
  (+code, (+e, w)) = h
  (code, ((lim, e), w))

# LEMMA: the bytes that both tries of ../group.bend give (Fast and Plain: each has its limit lim) are the modules with such a code
def bytes(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +lim: U32, +out: List<&2, Word(8n)>, e: {Bg.Bodies.bytes(Bodies(rt, n, ds), lim) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, List<&2, U32>, code => K.P2(Lk.Coded(Got(rt, n, ds), Many(rt, n, ds), code), {Bg.Modules.bytes(Many(rt, n, ds), code) == out : List<&2, Word(8n)>})>:
  bytes.of(rt, n, ds, lim, out, Op.map.some(List<&2, U32>, List<&2, Word(8n)>, ws => Bg.Modules.bytes(Many(rt, n, ds), ws), Bg.Program.code(Got(rt, n, ds), Many(rt, n, ds), Lk.Top(Got(rt, n, ds)), lim), out, e))

# LAW: the program that the compiler for many lanes makes of the book ds comes to its first turn, or it has no memory for its start, and from the first turn on it does on one lane what
# Native says of the source of a program of this book.
# most: the pages that the host allows
def made(+n: Nat, +ds: List<&2, Bk.Def>, +os: List<&2, Nat>, +code: List<&2, U32>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32,
  valid: Valid(Rts(), n, ds, os), +hm: {U32.is_lt(most, 65536) == True{} : Bool},
  +e: Lk.Coded(Got(Rts(), n, ds), Many(Rts(), n, ds), code)) -> Does(Rts(), n, ds, Many(Rts(), n, ds), code, nf, rounds, grows, i, qs, most):
  does(Rts(), n, ds, os, Many(Rts(), n, ds), code, nf, rounds, grows, i, qs, most, Lf.runtime.of(Bg.Layout()), valid, hm, e)
