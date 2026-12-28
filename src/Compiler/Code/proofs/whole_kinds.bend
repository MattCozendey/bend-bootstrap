# Wholes keep kinds: the whole of a program, a value or a step has the kinds it had
# ===============================================================================
#
# Cd.Code.whole and W.Val.all change only the quantities of pairs, and keep each name, so the
# kinds of kinds.bend hold of the whole book as they hold of the book.

import Base
import ../impl.bend as Cd
import ./kinds.bend as K
import ./whole.bend as W

# the whole of a program whose defs have their kinds has them too
def dfs.whole(+kd: List<&2, Cd.Def>, p: K.Dfs(kd, kd)) -> K.Dfs(W.Defs.whole(kd), W.Defs.whole(kd)):
  ?TODO

# the whole of a value of the shape s, in the whole program
def wf.whole(+v: Cd.Val, +kd: List<&2, Cd.Def>, +s: K.Shape, w: K.Wf(v, kd, s)) -> K.Wf(W.Val.all(v), W.Defs.whole(kd), s):
  ?TODO

# the whole of a step whose kinds hold, in the whole program
def wp.whole(+s: Cd.Step, +kd: List<&2, Cd.Def>, w: K.Wp(s, kd)) -> K.Wp(W.Step.whole(s), W.Defs.whole(kd)):
  ?TODO
