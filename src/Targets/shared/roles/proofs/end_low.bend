# Rt.output of a main leaves the low words and the slots alone
# ============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../codec.bend as Cd
import ../main.bend as Ma
import ./closed.bend as Cl
import ./end_funs.bend as Fd
import ./main_end_spec.bend as Es
import ./low_kept.bend as Lo
import ./low_strict.bend as Lw
import ./low_code.bend as Lc

def Write(+b: Nat) -> Nat:
  Cd.Code.field.write(Ma.Code.codec(b))

def Out.flags() -> Lc.Flags():
  [False{}, True{}, False{}, False{}]

def Write.flags() -> Lc.Flags():
  [True{}, False{}, False{}]

def Sigs(+b: Nat) -> Lc.Sigs():
  [Lc.Sig{Rt.Rt.output(), Out.flags()}, Lc.Sig{Write(b), Write.flags()}]

def Out.ok(+b: Nat, +y: Rt.Layout) -> Data:
  Cl.T(Lc.check(Lw.Fun.code(Ma.Fun.output(b, y)), Sigs(b), Out.flags()))

def Write.ok(+b: Nat) -> Data:
  Cl.T(Lc.check(Lw.Fun.code(Cd.Fun.field.write(Ma.Code.codec(b))), Sigs(b), Write.flags()))

# the functions of a role come after those of the runtime
def output.at(c: Nat, +y: Rt.Layout) -> Out.ok(Nat.add(127n, c), y):
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      output.at(p, y)

def write.at(c: Nat) -> Write.ok(Nat.add(127n, c)):
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      write.at(p)

def output.ok(+b: Nat, +y: Rt.Layout, +lb: Gc.Le(127n, b)) -> Out.ok(b, y):
  %K.le.sub(127n, b, lb) : Out.ok(_, y)
  output.at(Nat.sub(b, 127n), y)

def write.ok(+b: Nat, +lb: Gc.Le(127n, b)) -> Write.ok(b):
  %K.le.sub(127n, b, lb) : Write.ok(_)
  write.at(Nat.sub(b, 127n))

def found(+gs: Cl.Funs(), +u: Nat, +f: Nt.Fun, +us: Lc.Sigs(), +fs: Lc.Flags(), +e: Es.Is.fun(gs, u, f), h: Cl.T(Lc.Fun.check(Some{f}, us, fs))) -> Cl.T(Lc.Fun.check(Nt.Fun.find(gs, Nt.Fn.rt{u}), us, fs)):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, Nt.Fn.rt{u}), Some{f}, e) : Cl.T(Lc.Fun.check(_, us, fs))
  h

def checks(+gs: Cl.Funs(), +b: Nat, +lb: Gc.Le(127n, b), +y: Rt.Layout, +eo: Es.Is.fun(gs, Rt.Rt.output(), Ma.Fun.output(b, y)), +ew: Es.Is.fun(gs, Write(b), Cd.Fun.field.write(Ma.Code.codec(b)))) -> Lc.Checks(Sigs(b), Sigs(b), gs):
  (found(gs, Rt.Rt.output(), Ma.Fun.output(b, y), Sigs(b), Out.flags(), eo, output.ok(b, y, lb)), (found(gs, Write(b), Cd.Fun.field.write(Ma.Code.codec(b)), Sigs(b), Write.flags(), ew, write.ok(b, lb)), Unit{}))

# FACT: with the address a past the first cell
def output(+n: Nat, +x: Ss.Fix, +gs: Cl.Funs(), +ag: Fd.Same(x, gs), +b: Nat, +lb: Gc.Le(127n, b), +y: Rt.Layout, +eo: Es.Is.fun(gs, Rt.Rt.output(), Ma.Fun.output(b, y)), +ew: Es.Is.fun(gs, Write(b), Cd.Fun.field.write(Ma.Code.codec(b))), +w: Nt.Wd, +a: Nat, +i: Nt.Wd, +st: Nt.Wd, +s: Nt.State, +k: Nat, +m0: Lo.Ws(), +le: Gc.Le(Nat.add(k, 24n), a), +h: Lo.Safe(k, m0, s)) ->
  Lo.P(k, m0, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.output()}, [w, Nt.Wd.adr{a}, i, st], s, gs)):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.output()}), Some{Ma.Fun.output(b, y)}, eo) : Lo.P(k, m0, Nt.Res.code(Nt.Fun.code(_, 4n), c => Nt.Ins.run(n, c, [w, Nt.Wd.adr{a}, i, st], s, gs)))
  Lc.goes(n, Lw.Fun.code(Ma.Fun.output(b, y)), x, gs, ag, Sigs(b), checks(gs, b, lb, y, eo, ew), Out.flags(), [w, Nt.Wd.adr{a}, i, st], s, k, m0, output.ok(b, y, lb), (Unit{}, ((a, ({==}, le)), (Unit{}, (Unit{}, Unit{})))), h)
