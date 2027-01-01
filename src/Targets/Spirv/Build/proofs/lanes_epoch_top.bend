# The bound of the epoch
# ======================
#
# lanes_now.bend says before which number the epoch is: Epoch.top between two stops, Epoch.stops in a stop. FACTS: what follows from it.
#   soon   it is before Epoch.end, also one stop later
#   few    a turn can begin one more stop: M.Few of lanes_main.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as O
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N

# the number after one before c is before d
def next(+e: U32, +c: U32, +d: U32, +cd: S.Yes(U32.is_lt(c, d)), +h: S.Yes(U32.is_lt(e, c))) -> S.Yes(U32.is_lt(U32.inc(e), d)):
  O.le.lt.trans(U32.inc(e), c, d, Na.inc.le(e, c, h), cd)

def more(+e: U32, +c: U32, +d: U32, +cd: S.Yes(U32.is_lt(c, d)), +h: S.Yes(U32.is_lt(e, c))) -> S.Yes(U32.is_lt(e, d)):
  O.lt.trans(e, c, d, h, cd)

def soon.if(many: Bool, +e: U32, +h: S.Yes(U32.is_lt(e, Bool.pick(U32, many, 4294967288, 4294967289)))) -> S.Yes(U32.is_lt(e, 4294967289)):
  match many:
    case True{}:
      more(e, 4294967288, 4294967289, {==}, h)
    case False{}:
      h

# with a checkpoint
def soon(+e: U32, +m: U32, +c: Ss.Call, +h: S.Yes(U32.is_lt(e, N.Epoch.top(m, Some{c})))) -> S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())):
  next(e, 4294967289, N.Epoch.end(), {==}, soon.if(U32.is_eq(m, G.Mode.many()), e, h))

def end(+e: U32, +m: U32, ck: Maybe<&2, Ss.Call>, +h: S.Yes(U32.is_lt(e, N.Epoch.top(m, ck)))) -> S.Yes(U32.is_lt(e, N.Epoch.end())):
  match ck:
    case None{}:
      h
    case Some{_}:
      more(e, 4294967289, N.Epoch.end(), {==}, soon.if(U32.is_eq(m, G.Mode.many()), e, h))

def few(+e: U32, +h: S.Yes(U32.is_lt(e, N.Epoch.end()))) -> S.Yes(U32.is_lt(U32.inc(e), 4294967294)):
  next(e, N.Epoch.end(), 4294967294, {==}, h)

def small(+e: U32, +h: S.Yes(U32.is_lt(e, N.Epoch.end()))) -> S.Yes(U32.is_lt(e, 4294967294)):
  more(e, N.Epoch.end(), 4294967294, {==}, h)

# of the state between two stops
def small.top(+e: U32, +m: U32, +ck: Maybe<&2, Ss.Call>, +h: S.Yes(U32.is_lt(e, N.Epoch.top(m, ck)))) -> S.Yes(U32.is_lt(e, 4294967294)):
  small(e, end(e, m, ck, h))
