# The runtime of the lanes is code that the link takes
# ====================================================
#
# valid_lane.bend has each function by itself, with no bound for the calls. Here the runtime has the bounds of ../../../../Compiler/Select/proofs/valid.bend, as a program needs them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../tuning.bend as Tune
import ./valid.bend as Va

def Rts() -> List<&2, Nt.Fun>:
  Rl.Runtime.funs(Tune.layout())

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# the functions of a program: the runtime, the function that starts it with the functions rest behind it, and those of the homes
def With(+s: Nt.Ins, +rest: List<&2, Nt.Fun>, +hs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rts(), Con{Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, s}, rest}), hs)

# LEMMA: in any such program all functions of the runtime are valid
def all(+s: Nt.Ins, +rest: List<&2, Nt.Fun>, +hs: List<&2, Nt.Fun>) -> T(Va.Fun.all_valid(True{}, Rts(), With(s, rest, hs), V.Depths())):
  {==}

# LEMMA: and Rt.alloc and Rt.run are there
def alloc(+s: Nt.Ins, +rest: List<&2, Nt.Fun>, +hs: List<&2, Nt.Fun>) -> T(Nt.Fun.is_in(With(s, rest, hs), Nt.Fn.rt{Rt.Rt.alloc()}, 1n)):
  {==}

def run(+s: Nt.Ins, +rest: List<&2, Nt.Fun>, +hs: List<&2, Nt.Fun>) -> T(Nt.Fun.is_in(With(s, rest, hs), Nt.Fn.rt{Rt.Rt.run()}, 2n)):
  {==}

def all.app(as: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, a: T(Va.Fun.all_valid(True{}, as, fs, ds)), b: T(Va.Fun.all_valid(True{}, bs, fs, ds))) -> T(Va.Fun.all_valid(True{}, List.append(&2, Nt.Fun, as, bs), fs, ds)):
  match as a:
    case Nil{} _:
      b
    case Con{Nt.Fun{+f, +n, +c}, +r} +a0:
      +x = Nat.is_lt(n, Nt.Fun.limit()) && Va.Ins.is_valid(True{}, c, n, fs, ds, Nt.Fn.depth(f, ds))
      K.and.i(x, Va.Fun.all_valid(True{}, List.append(&2, Nt.Fun, r, bs), fs, ds), K.and.l(x, Va.Fun.all_valid(True{}, r, fs, ds), a0),
        all.app(r, bs, fs, ds, K.and.r(x, Va.Fun.all_valid(True{}, r, fs, ds), a0), b))

# LEMMA: a program is valid for the link when its start and its homes are
def program(+s: Nt.Ins, +rest: List<&2, Nt.Fun>, +ps: List<&2, Nt.Part>,
  +a: T(Va.Fun.all_valid(True{}, Con{Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, s}, rest}, With(s, rest, Nt.Parts.funs(ps)), V.Depths())), +b: T(Va.Fun.all_valid(True{}, Nt.Parts.funs(ps), With(s, rest, Nt.Parts.funs(ps)), V.Depths()))) ->
  T(Va.Program.is_valid(True{}, Rp.Source.program(~Tune.layout(), Rp.Source{Rts(), Con{Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, s}, rest}, ps}), V.Depths())):
  +hs = Nt.Parts.funs(ps)
  +ss = {Con{Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, s}, rest} : List<&2, Nt.Fun>}
  +fs = With(s, rest, hs)
  +i1 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)
  +i2 = Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n)
  K.and.i(i1 && i2, Va.Fun.all_valid(True{}, fs, fs, V.Depths()), K.and.i(i1, i2, alloc(s, rest, hs), run(s, rest, hs)),
    all.app(List.append(&2, Nt.Fun, Rts(), ss), hs, fs, V.Depths(), all.app(Rts(), ss, fs, V.Depths(), all(s, rest, hs), a), b))
