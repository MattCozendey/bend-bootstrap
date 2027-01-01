# A call that gives a value to a frame is there
# ============================================
#
# There of ./lanes_state.bend: Flow is stuck at the start of a block only when a function gets its argument. A frame gets its value in one way, and a block that is no such block is wrong there.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S

def start(ok: Bool, c: Fl.Code, +vs: Fl.Val, +fs: S.Frames()) -> {S.Is.stuck(Fl.Step.start(ok, c, vs, fs)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: S.Frames()) -> {S.Is.stuck(Fl.Step.enter(b, w, vs, fs)) == False{} : Bool}:
  match b:
    case Some{Fl.Block{_, +w2, +n, +c}}:
      start(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)
    case None{}:
      {==}

# LEMMA
def gives(+bs: S.Blocks(), +v: Fl.Val, fs: S.Frames()) -> S.There(bs, Ss.Give.call(v, fs)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      enter(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, rest)

# LEMMA. So is one that computes a value
def suits(+bs: S.Blocks(), +v: Fl.Val, +fs: S.Frames(), +g: {Ss.Call.is_good(Ss.Give.call(v, fs)) == True{} : Bool}) -> S.Call.suits(bs, Ss.Give.call(v, fs)):
  (g, gives(bs, v, fs))

# LEMMA. Only a function with its argument is not there
def frame(+bs: S.Blocks(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames()) -> S.There(bs, Ss.Call.block{f, Fl.Way.frame{}, vs, fs}):
  enter(Fl.Block.find(bs, f), Fl.Way.frame{}, vs, fs)

def run(+bs: S.Blocks(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames()) -> S.There(bs, Ss.Call.block{f, Fl.Way.run{}, vs, fs}):
  enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs)

def exp(+bs: S.Blocks(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames()) -> S.There(bs, Ss.Call.block{f, Fl.Way.exp{}, vs, fs}):
  enter(Fl.Block.find(bs, f), Fl.Way.exp{}, vs, fs)
