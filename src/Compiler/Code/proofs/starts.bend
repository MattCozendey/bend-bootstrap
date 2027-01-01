# Kinds: runs that start in the middle
# ====================================
#
# The code of a book ds can start at each entry of a def, with a function value on a
# term, with a thunk, and with a frame on what it waits for. Here is that such a start is
# well formed, so that run.wp and run.fine say what its run does. The frames below are
# well formed too (K.Fr); or nothing is known of them (under.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./kinds.bend as K
import ./step.bend as S
import ./book.bend as B

# What a state holds
# ------------------

# Starts on frames that are known
# -------------------------------

# the value f on the term x; d: x is dead
def fun.wp(+ds: List<&2, Bk.Def>, +d: Bool, +f: Cd.Val, +x: Cd.Val, +fs: List<&2, Cd.Frame>, wf: K.Wf(f, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), wx: K.Wf(x, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), h: K.Fr(fs, Nv.Book.code(ds), K.Sort.term{})) ->
  K.Wp(Cd.Step.app(Nv.Book.code(ds), d, f, x, fs), Nv.Book.code(ds)):
  S.app.wp(Nv.Book.code(ds), d, f, x, fs, B.book.k(ds), wf, wx, h)

# Starts on any frames
# --------------------
#
# bs: the frames. Each state is fine until they get a value, which is a well formed value
# of a term (U.Und).
