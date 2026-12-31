# The program of a book is never wrong
# ====================================
#
# FACT safe: Safe.law of steps.bend. It is the law of the ordinary compiler (Build/program.bend, prog.safe).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Stu
import ../../target.bend as T
import ./steps.bend as Sp

def safe.no(+q: Fs.Prog, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, f: Fs.Safe(q, i, rs), +m: Nat, w: {Fs.Flow.run(m, q, i, rs) == Nt.End.wrong{} : Nt.End}) -> Empty:
  f(m, w)

def safe.of(~limits: Cfg.Limits, +q: Fs.Prog, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +e: {q == Pr.Book.prog(~limits, n, ds, hs) : Fs.Prog}, +m: Nat, w: {Fs.Flow.run(m, q, i, rs) == Nt.End.wrong{} : Nt.End}) -> Empty:
  safe.no(Pr.Book.prog(~limits, n, ds, hs), i, rs, Pr.prog.safe(~limits, n, ds, hs, ok, i, rs), m, (%e : {Fs.Flow.run(m, _, i, rs) == Nt.End.wrong{} : Nt.End}; w))

# FACT: Safe.law of steps.bend
def safe(~limits: Cfg.Limits, run: Ro.Run, good: Sp.Run.good(~limits, run), wrong: Sp.Run.wrong(run)) -> Empty:
  match run good wrong:
    case Ro.Run{+q, +p, +i, +rs} Tuple{+n, Tuple{+ds, Tuple{+hs, Tuple{_, Tuple{+closed, Tuple{+e, _}}}}}} Tuple{+m, w}:
      safe.of(~limits, q, i, rs, n, ds, hs, closed, e, m, w)

# With the numbers of the targets
# -------------------------------

def wasm() -> Sp.Safe.law(~Tune.limits()):
  run => good => wrong => safe(~Tune.limits(), run, good, wrong)

def spirv() -> Sp.Safe.law(~Stu.limits()):
  run => good => wrong => safe(~Stu.limits(), run, good, wrong)
