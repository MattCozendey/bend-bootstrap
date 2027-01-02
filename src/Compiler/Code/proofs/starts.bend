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

# Starts on any frames
# --------------------
#
# bs: the frames. Each state is fine until they get a value, which is a well formed value
# of a term (U.Und).
