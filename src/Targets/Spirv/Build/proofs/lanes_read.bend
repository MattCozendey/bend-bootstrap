# What the host reads from the bytes of the lane compiler
# =======================================================
#
# The bytes of a program are its modules and its code (`bytes` of ./lanes_made_runs.bend). LAW read: the host takes them apart again. With many lanes it has the two
# modules, else the machine for one lane, and in both cases the code that `made` speaks of.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/impl.bend as Bd
import ../../tuning.bend as Tune
import ../../Model/impl.bend as Sv
import ../../Model/shared/dispatch.bend as Ds
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/checks.bend as Ck
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../../Link/proofs/bytes_same.bend as Sa
import ../../Link/proofs/decode_prog.bend as Dp
import ../impl.bend as Bui
import ../group.bend as Bg
import ./two_modules.bend as Tm
import ./lanes_linked.bend as Lkd
import ./lanes_x2_bytes.bend as Xb
import ./lanes_parts.bend as Pa
import ./lanes_made_runs.bend as Mr

# the machine for one lane, as the host takes it
def One() -> Sv.Spirv.Part:
  Sv.Spirv.Part{Ck.Tree(List.length(&2, U32, Ma.Machine.words())), Ds.Code.of(Ck.Tree(List.length(&2, U32, Ma.Machine.words())))}

def Parts(many: Bool) -> List<&2, Sv.Spirv.Part>:
  match many:
    case True{}:
      [Pa.Wait(), Pa.Group()]
    case False{}:
      [One()]

def box.is(+b: Lk.Box, ws: List<&2, U32>) -> {Bui.Code.bytes.box(b, ws) == Bui.Code.bytes(Lk.Box.words(b), ws) : List<&2, Word(8n)>}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the writer of the compiler is the one of the link
def one.bytes(+b: Lk.Box, +ws: List<&2, U32>) -> {Ls.Code.bytes(Lk.Box.words(b), ws) == Bui.Code.bytes(Lk.Box.words(b), ws) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Ls.Code.bytes(Lk.Box.words(b), ws), Ls.Code.bytes.box(b, ws), Bui.Code.bytes(Lk.Box.words(b), ws), Equal.sym(List<&2, Word(8n)>, Ls.Code.bytes.box(b, ws), Ls.Code.bytes(Lk.Box.words(b), ws), Dp.code.bytes.box.eq.of(b, ws)),
    Equal.trans(List<&2, Word(8n)>, Ls.Code.bytes.box(b, ws), Bui.Code.bytes.box(b, ws), Bui.Code.bytes(Lk.Box.words(b), ws), Sa.code.bytes.box.same(b, ws), box.is(b, ws)))

def few.of(+bs: List<&2, Cd.Body>, +many: Bool, +code: List<&2, U32>, h: Lkd.Fits(bs, many, code)) -> Dp.CodeFits(code):
  (a, _) = h
  (_, f) = a
  f

def few(+bs: List<&2, Cd.Body>, +many: Bool, +code: List<&2, U32>, +e: Lkd.Coded(bs, many, code)) -> Dp.CodeFits(code):
  few.of(bs, many, code, Lkd.code.is(bs, many, code, e))

# LEMMA: from the modules with this code
def modules(many: Bool, +code: List<&2, U32>, few: Dp.CodeFits(code)) -> {Tm.Read(Bg.Modules.bytes(many, code)) == Some{Sv.Spirv.Program{Parts(many), code}} : Maybe<&2, Sv.Spirv.Program>}:
  match many:
    case True{}:
      Tm.shaders(G.Wait.shader(), G.Group.shader(), code, Xb.wait.fits(Unit{}), Xb.group.fits(Unit{}), Pa.Wait(), Pa.Group(), Pa.wait(), Pa.group(), few)
    case False{}:
      %one.bytes(Lk.Box{}, code) : {Tm.Read(_) == Some{Sv.Spirv.Program{[One()], code}} : Maybe<&2, Sv.Spirv.Program>}
      Dp.program.machine(code, few)

# LAW: the bytes out that the compiler makes of the book ds with the runtime rt
def Reads(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +out: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, U32>, code => K.P2(Lkd.Coded(Mr.Got(rt, n, ds), Mr.Many(rt, n, ds), code),
    {Tm.Read(out) == Some{Sv.Spirv.Program{Parts(Mr.Many(rt, n, ds)), code}} : Maybe<&2, Sv.Spirv.Program>})>

def read.of(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +out: List<&2, Word(8n)>,
  h: Sigma<&2, &2, List<&2, U32>, code => K.P2(Lkd.Coded(Mr.Got(rt, n, ds), Mr.Many(rt, n, ds), code), {Bg.Modules.bytes(Mr.Many(rt, n, ds), code) == out : List<&2, Word(8n)>})>) -> Reads(rt, n, ds, out):
  (+code, (+e, +w)) = h
  +bs = Mr.Got(rt, n, ds)
  (code, (e, (%w : {Tm.Read(_) == Some{Sv.Spirv.Program{Parts(Mr.Many(rt, n, ds)), code}} : Maybe<&2, Sv.Spirv.Program>}; modules(Mr.Many(rt, n, ds), code, few(bs, Mr.Many(rt, n, ds), code, e)))))

def read.lim(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +lim: U32, +out: List<&2, Word(8n)>, e: {Bg.Bodies.bytes(Mr.Bodies(rt, n, ds), lim) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) -> Reads(rt, n, ds, out):
  read.of(rt, n, ds, out, Mr.bytes(rt, n, ds, lim, out, e))

# the first try
def read(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +out: List<&2, Word(8n)>, e: {Bg.Fast(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) -> Reads(rt, n, ds, out):
  read.lim(rt, n, ds, Bui.Locals.few(), out, e)

# the second try
def read.plain(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +out: List<&2, Word(8n)>, e: {Bg.Plain(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) -> Reads(rt, n, ds, out):
  read.lim(rt, n, ds, Bui.Locals.most(), out, e)
