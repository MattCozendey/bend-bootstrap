# Link: runs of short codes
# =========================
#
# A place (Pl) is all that the code of an expression leaves as it is: the module, the
# frame and the store. Runs(p, xs, st, h, l, ys, su): the run gets from the code xs to the
# code ys after it, from the operands st to su. h and l are in the local for words that a
# code uses twice; what a code leaves there does not matter.

import Base
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../Emit/impl.bend as Em
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/step.bend as S
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/cost.bend as Co
import ../../shared/proofs/memstep.bend as Ms
import ../../shared/proofs/frag.bend as Fg
import ./nums.bend as Nu
import ./low.bend as Lo
import ../../../Native/impl.bend as Im

def Is() -> Data:
  List<&2, Em.Instr>

def Els() -> Data:
  List<&2, Fg.El>

def Values() -> Data:
  List<&2, Sx.Wasm.Value>

type Pl is Data:
  Pl{
    # what never changes in a run; the numbers of the names; what a call may cost
    fx: Ex.Wasm.Fixed, o: Ms.Out, n: Nu.Nums, z: Nat,
    # the frame, the operands under those of the code, the locals, and the local for a
    # word that is used twice
    e: S.Env, base: Values(), ls: Values(), t: U32,
    # the registers, the pages and the bytes of the memory, and the answers to grows
    gl: Values(), pages: Nat, mem: Ms.Two, gr: List<&2, Bool>}

def Pl.n(p: Pl) -> Nu.Nums:
  match p:
    case Pl{_, _, n, _, _, _, _, _, _, _, _, _}:
      n

def hi.n(p: Pl) -> U32:
  Em.Hi(Nu.Lab(Pl.n(p), Im.Name.bool(False{})), 16)


def hi.Lab(p: Pl) -> U32:
  Em.Hi(Nu.Lab(Pl.n(p), Im.Name.bool(True{})), 16)


def Pl.t(p: Pl) -> U32:
  match p:
    case Pl{_, _, _, _, _, _, _, t, _, _, _, _}:
      t

def put.At(e: Im.Exp, p: Pl, hp: Em.Hp, ps: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Em.Exp.put(e, Em.At{Pl.t(p), hp}, ps)


def Pl.ls(p: Pl) -> Values():
  match p:
    case Pl{_, _, _, _, _, _, ls, _, _, _, _, _}:
      ls

# the function has the local t
def Ready(+p: Pl) -> Data:
  Fg.InLocals(Pl.t(p), Pl.ls(p))

# Runs
# ----

def To(p: Pl, -xs: Is(), -st: Els(), -h: U32, -l: U32, -ys: Is(), -su: Els(), -h2: U32, -l2: U32) -> Data:
  match p:
    case Pl{fx, o, n, z, e, base, ls, t, gl, pages, mem, gr}:
      Fg.Gets(fx, e, Lo.Low.code(xs, n), st, base, ls, t, h, l, Ms.St(o, gl, pages, mem, gr), Fg.Mc{su, h2, l2}, Lo.Low.code(ys, n), z)

def Runs(-p: Pl, -xs: Is(), -st: Els(), -h: U32, -l: U32, -ys: Is(), -su: Els()) -> Data:
  Sigma<&2, &2, U32, h2 => Sigma<&2, &2, U32, l2 => To(p, xs, st, h, l, ys, su, h2, l2)>>

def none(p: Pl, +xs: Is(), -st: Els(), +h: U32, +l: U32) -> Runs(p, xs, st, h, l, xs, st):
  match p:
    case Pl{+fx, +o, +n, +z, +e, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      (h, (l, R.here(fx, Fg.Pos(e, Lo.Low.code(xs, n), st, base, ls, t, h, l, Ms.St(o, gl, pages, mem, gr)), Co.Cost(Lo.Low.code(xs, n), z))))

def to.then(p: Pl, +xs: Is(), -st: Els(), -h: U32, -l: U32, +ys: Is(), -su: Els(), -h2: U32, -l2: U32, +zs: Is(), -sv: Els(), -h3: U32, -l3: U32, a: To(p, xs, st, h, l, ys, su, h2, l2), b: To(p, ys, su, h2, l2, zs, sv, h3, l3)) ->
  To(p, xs, st, h, l, zs, sv, h3, l3):
  match p:
    case Pl{+fx, +o, +n, +z, +e, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      R.trans(fx, Fg.Pos(e, Lo.Low.code(xs, n), st, base, ls, t, h, l, s), Fg.Pos(e, Lo.Low.code(ys, n), su, base, ls, t, h2, l2, s), Fg.Pos(e, Lo.Low.code(zs, n), sv, base, ls, t, h3, l3, s),
        Co.Cost(Lo.Low.code(xs, n), z), Co.Cost(Lo.Low.code(ys, n), z), Co.Cost(Lo.Low.code(zs, n), z), a, b)

def then.of(+p: Pl, +xs: Is(), -st: Els(), -h: U32, -l: U32, +ys: Is(), -su: Els(), -h2: U32, -l2: U32, +zs: Is(), -sv: Els(), a: To(p, xs, st, h, l, ys, su, h2, l2), b: Runs(p, ys, su, h2, l2, zs, sv)) -> Runs(p, xs, st, h, l, zs, sv):
  (+h3, c) = b
  (+l3, d) = c
  (h3, (l3, to.then(p, xs, st, h, l, ys, su, h2, l2, zs, sv, h3, l3, a, d)))

# a code, then another one
def then(+p: Pl, +xs: Is(), -st: Els(), -h: U32, -l: U32, +ys: Is(), -su: Els(), +zs: Is(), -sv: Els(), a: Runs(p, xs, st, h, l, ys, su), b: @+h2: U32 -> @+l2: U32 -> Runs(p, ys, su, h2, l2, zs, sv)) -> Runs(p, xs, st, h, l, zs, sv):
  (+h2, c) = a
  (+l2, d) = c
  then.of(p, xs, st, h, l, ys, su, h2, l2, zs, sv, d, b(h2, l2))

# the code xs is the fragment fs, then ps, and fs computes su from st
def frag(p: Pl, -xs: Is(), +ps: Is(), +fs: List<&2, Fg.Fr>, +st: Els(), +h: U32, +l: U32, +su: Els(), +h2: U32, +l2: U32, +r: Ready(p),
  c: {Lo.Low.code(xs, Pl.n(p)) == Fg.Fr.put(Pl.t(p), fs, Lo.Low.code(ps, Pl.n(p))) : List<&2, C.As>}, +eq: {Fg.Fr.exec(fs, st, h, l) == Some{Fg.Mc{su, h2, l2}} : Maybe<&2, Fg.Mc>}) -> Runs(p, xs, st, h, l, ps, su):
  match p:
    case Pl{+fx, +o, +n, +z, +e, +base, +ls, +t, +gl, +pages, +mem, +gr}:
      +s = Ms.St(o, gl, pages, mem, gr)
      (h2, (l2, (%Equal.sym(List<&2, C.As>, Lo.Low.code(xs, n), Fg.Fr.put(t, fs, Lo.Low.code(ps, n)), c) : Fg.Gets(fx, e, _, st, base, ls, t, h, l, s, Fg.Mc{su, h2, l2}, Lo.Low.code(ps, n), z);
        Fg.run(fs, fx, e, t, Lo.Low.code(ps, n), st, base, ls, h, l, s, Fg.Mc{su, h2, l2}, z, r, eq) : To(p, xs, st, h, l, ps, su, h2, l2))))
