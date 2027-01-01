import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/low.bend as Lo
import ../../tuning.bend as Tun
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_turn.bend as Du
import ./lanes_done_answer.bend as An
import ./lanes_done_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St
import ./lanes_done_closed.bend as Cl
import ./lanes_done_look.bend as Lk

# The way goes on
# ===============
#
# For Done.law. The way says what comes next, and the real lane is beside it at the start of a dispatch. LEMMA turn: a turn of the real lane is the turn of the way, and it stands again. LEMMA pages: so it is with an answer of the host

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# The steps that are left
# -----------------------

def pend.one(keep: Bool, last: Bool, +k: Nat) -> Gc.Le(Nat.add(St.Pend(keep, last), k), 1n+k):
  match keep last:
    case True{} False{}:
      K.le.refl(1n+k)
    case True{} True{}:
      K.le.succ(k, k, K.le.refl(k))
    case False{} True{}:
      K.le.succ(k, k, K.le.refl(k))
    case False{} False{}:
      K.le.succ(k, k, K.le.refl(k))

def two.up(a: Nat, +r: Nat, +c: Nat, +k: Nat, h: Gc.Le(Nat.add(a, Nat.add(Nat.double(1n+r), c)), 1n+k)) -> Gc.Le(1n+Nat.add(Nat.double(r), c), k):
  match a:
    case 0n:
      h
    case 1n++b:
      two.up(b, r, c, k, K.le.trans(Nat.add(b, Nat.add(Nat.double(1n+r), c)), Nat.add(1n+b, Nat.add(Nat.double(1n+r), c)), 1n+k, K.le.succ(Nat.add(b, Nat.add(Nat.double(1n+r), c)), Nat.add(b, Nat.add(Nat.double(1n+r), c)), K.le.refl(Nat.add(b, Nat.add(Nat.double(1n+r), c)))), h))

def lt.self(t: Nat) -> {Nat.is_lt(t, t) == False{} : Bool}:
  match t:
    case 0n:
      {==}
    case 1n+a:
      lt.self(a)

def left.of(+t: Nat, r: Nat, +m: Nat, +e: {Nat.add(t, r) == m : Nat}, h: Gc.Le(1n+t, m)) -> Hp.Ex(Nat, s => {r == 1n+s : Nat}):
  match r:
    case 0n:
      K.ft(Hp.Ex(Nat, s => {0n == 1n+s : Nat}), Equal.trans(Bool, True{}, Nat.is_lt(t, t), False{}, Equal.sym(Bool, Nat.is_lt(t, t), True{}, K.le.lt(t, t, (%Equal.trans(Nat, m, Nat.add(t, 0n), t, Equal.sym(Nat, Nat.add(t, 0n), m, e), K.add.zero(t)) : Gc.Le(1n+t, _); h))), lt.self(t)))
    case 1n++s:
      (s, {==})

def few.turn.at(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +t: Nat, +k: Nat, +s: Nat, +e: {Nat.add(t, 1n+s) == St.Most(p, X.Fixed.x(z)) : Nat}, +f: Gc.Le(Nat.add(St.Pend(keep, last), Nat.add(Nat.double(1n+s), St.Rest(p, X.Fixed.x(z), xs))), 1n+k)) -> St.Few(p, z, xs, k2, False{}, 1n+t, k):
  +c = St.Rest(p, X.Fixed.x(z), xs)
  (s, (Equal.trans(Nat, Nat.add(1n+t, s), Nat.add(t, 1n+s), St.Most(p, X.Fixed.x(z)), Equal.sym(Nat, Nat.add(t, 1n+s), Nat.add(1n+t, s), K.add.succ(t, s)), e),
    K.le.trans(Nat.add(St.Pend(k2, False{}), Nat.add(Nat.double(s), c)), 1n+Nat.add(Nat.double(s), c), k, pend.one(k2, False{}, Nat.add(Nat.double(s), c)), two.up(St.Pend(keep, last), s, c, k, f))))

def few.turn.of(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +t: Nat, +k: Nat, +r: Nat, s: Hp.Ex(Nat, s => {r == 1n+s : Nat}), +e: {Nat.add(t, r) == St.Most(p, X.Fixed.x(z)) : Nat}, +f: Gc.Le(Nat.add(St.Pend(keep, last), Nat.add(Nat.double(r), St.Rest(p, X.Fixed.x(z), xs))), 1n+k)) -> St.Few(p, z, xs, k2, False{}, 1n+t, k):
  (+s0, +q) = s
  few.turn.at(p, z, xs, keep, last, k2, t, k, s0, (%q : {Nat.add(t, _) == St.Most(p, X.Fixed.x(z)) : Nat}; e), (%q : Gc.Le(Nat.add(St.Pend(keep, last), Nat.add(Nat.double(_), St.Rest(p, X.Fixed.x(z), xs))), 1n+k); f))

# a turn costs one step, and keeps one for an answer
def few.turn(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +keep: Bool, +last: Bool, +k2: Bool, +t: Nat, +k: Nat, +le: Gc.Le(1n+t, St.Most(p, X.Fixed.x(z))), h: St.Few(p, z, xs, keep, last, t, 1n+k)) -> St.Few(p, z, xs, k2, False{}, 1n+t, k):
  (+r, (+e, +f)) = h
  few.turn.of(p, z, xs, keep, last, k2, t, k, r, left.of(t, r, St.Most(p, X.Fixed.x(z)), e, le), e, f)

# and the answer costs that one
def few.host(+p: St.Seg, +z: X.Fixed, +xs: X.Bs(), +t: Nat, +k: Nat, h: St.Few(p, z, xs, True{}, False{}, t, 1n+k)) -> St.Few(p, z, xs, True{}, True{}, t, k):
  h
