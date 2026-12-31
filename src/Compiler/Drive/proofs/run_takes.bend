# Drive: a frame gets what it waits for
# =====================================
#
# N.Stack.takes says of each frame of the program what it waits for, and that the first frame of K there
# waits for the same.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./run.bend as N

def same(b: Bool) -> R.True(Cd.Bool.is_eq(b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def eq.of(a: Bool, b: Bool, h: R.True(Cd.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def is.of(-a: Bool, +b: Bool, h: {a == b : Bool}) -> R.True(Cd.Bool.is_eq(a, b)):
  %Equal.sym(Bool, a, b, h) : R.True(Cd.Bool.is_eq(_, b))
  same(b)

# what the first frame of K at the frames fs waits for
def First.waits(+E: D.Env, fs: List<&2, Fl.Frame>) -> Bool:
  D.Tops.waits(D.Stack.den(E, fs))

# gs: the frames of K
def con(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +gs: List<&2, Cd.Frame>, +g: Bool, w: {N.Fn.waits(E, f) == g : Bool}, d: {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, t: {D.Top.waits(gs) == g : Bool},
  r: R.True(N.Stack.takes(E, fs, N.Fn.gives(E, f)))) -> R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, g)):
  K.and.i(Cd.Bool.is_eq(N.Fn.waits(E, f), g), Bool.and(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g), N.Stack.takes(E, fs, N.Fn.gives(E, f))), is.of(N.Fn.waits(E, f), g, w),
    K.and.i(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g), N.Stack.takes(E, fs, N.Fn.gives(E, f)),
      is.of(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g, (%Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}), Some{gs}, d) : {D.Tops.waits(_) == g : Bool}; t)), r))

def frame(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +g: Bool, h: R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, g))) -> R.True(Cd.Bool.is_eq(N.Fn.waits(E, f), g)):
  K.and.l(Cd.Bool.is_eq(N.Fn.waits(E, f), g), Bool.and(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g), N.Stack.takes(E, fs, N.Fn.gives(E, f))), h)

def tail(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +g: Bool, h: R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, g))) -> R.P2(R.True(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g)), R.True(N.Stack.takes(E, fs, N.Fn.gives(E, f)))):
  +a = Cd.Bool.is_eq(N.Fn.waits(E, f), g)
  +b = Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g)
  +c = N.Stack.takes(E, fs, N.Fn.gives(E, f))
  +k = {K.and.r(a, Bool.and(b, c), h) : R.True(Bool.and(b, c))}
  (K.and.l(b, c, k), K.and.r(b, c, k))

# the frames below
def rest(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +g: Bool, h: R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, g))) -> R.True(N.Stack.takes(E, fs, N.Fn.gives(E, f))):
  K.snd(R.True(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g)), R.True(N.Stack.takes(E, fs, N.Fn.gives(E, f))), tail(E, f, vs, fs, g, h))

# FACT: the first frame of K waits for a list exactly when that of the program does
def first(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +g: Bool, +h: R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, fs}, g))) -> {First.waits(E, Con{Fl.Frame{f, vs}, fs}) == N.Fn.waits(E, f) : Bool}:
  +k = {K.fst(R.True(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g)), R.True(N.Stack.takes(E, fs, N.Fn.gives(E, f))), tail(E, f, vs, fs, g, h)) : R.True(Cd.Bool.is_eq(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g))}
  Equal.trans(Bool, First.waits(E, Con{Fl.Frame{f, vs}, fs}), g, N.Fn.waits(E, f), eq.of(First.waits(E, Con{Fl.Frame{f, vs}, fs}), g, k), Equal.sym(Bool, N.Fn.waits(E, f), g, eq.of(N.Fn.waits(E, f), g, frame(E, f, vs, fs, g, h))))

# whatever they take
def top(fs: List<&2, Fl.Frame>, +E: D.Env, +g: Bool, +h: R.True(N.Stack.takes(E, fs, g))) -> R.True(N.Stack.takes(E, fs, N.Stack.top(E, fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{+f, +vs}, +rest0}:
      %Equal.sym(Bool, N.Fn.waits(E, f), g, eq.of(N.Fn.waits(E, f), g, frame(E, f, vs, rest0, g, h))) : R.True(N.Stack.takes(E, Con{Fl.Frame{f, vs}, rest0}, _))
      h
