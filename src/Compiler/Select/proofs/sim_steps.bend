# selection: the steps before the code of a block
# ===============================================
#
# A call of a block runs its code at once, or collects first.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_num.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_enter.bend as En
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_end.bend as Sn
import ./sim_test.bend as St

# Counts
# ------

def lt.more(a: Nat, b: Nat, +c: Nat, h: Gc.Lt(a, b)) -> Gc.Lt(a, Nat.add(b, c)):
  match a b:
    case 0n +b0:
      K.le.lt(0n, Nat.add(b0, c), K.le.trans(1n, b0, Nat.add(b0, c), K.lt.le(0n, b0, h), K.le.add(b0, c)))
    case 1n+(+p) 1n+q:
      lt.more(p, q, c, h)
    case 1n+(+p) 0n:
      K.lt.zero(Gc.Lt(1n+p, Nat.add(0n, c)), 1n+p, h)

# a steps more, for a <= 2
def lt.shift(a: Nat, +p: Nat, +b: Nat, few: Gc.Le(a, 2n), h: Gc.Lt(p, b)) -> Gc.Lt(Nat.add(a, p), Nat.add(3n, b)):
  match a:
    case 0n:
      K.le.lt(p, 3n+b, K.le.trans(1n+p, b, 3n+b, K.lt.le(p, b, h), Sh.le.up(3n, b)))
    case 1n:
      K.le.lt(p, 2n+b, K.le.trans(1n+p, b, 2n+b, K.lt.le(p, b, h), Sh.le.up(2n, b)))
    case 2n:
      K.le.lt(p, 1n+b, K.le.trans(1n+p, b, 1n+b, K.lt.le(p, b, h), Sh.le.up(1n, b)))
    case 3n+(+a1):
      K.ff(Gc.Lt(Nat.add(3n+a1, p), Nat.add(3n, b)), few)

def le.shift(a: Nat, +p: Nat, +q: Nat, few: Gc.Le(a, 2n), h: Gc.Le(p, 1n+q)) -> Gc.Le(Nat.add(a, p), Nat.add(3n, q)):
  match a:
    case 0n:
      K.le.trans(p, 1n+q, 3n+q, h, Sh.le.up(2n, 1n+q))
    case 1n:
      K.le.trans(p, 1n+q, 2n+q, h, Sh.le.up(1n, 1n+q))
    case 2n:
      h
    case 3n+(+a1):
      K.ff(Gc.Le(Nat.add(3n+a1, p), Nat.add(3n, q)), few)

def lt.up(+a: Nat, +p: Nat, +q: Nat, h: Gc.Lt(q, p)) -> Gc.Lt(q, Nat.add(a, p)):
  K.le.lt(q, Nat.add(a, p), K.le.trans(1n+q, p, Nat.add(a, p), K.lt.le(q, p, h), Sh.le.up(a, p)))

# the steps of a code are less than those of a collection
def code.few(+max: Nat, +p: Nat, h: Gc.Lt(p, Sn.Code.steps())) -> Gc.Lt(p, 1n+Gc.Steps(max)):
  lt.more(p, 65n, Nat.double(Nat.mul(max, Nt.Page.words())), h)

# Ends
# ----

def shift.call(+x: Ss.Fix, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, few: Gc.Le(a, 2n), h: Ss.Ends.call(x, 1n, p, t, r)) -> Ss.Ends.call(x, 3n, Nat.add(a, p), t, r):
  match h:
    case Tuple{+i, Tuple{+s, Tuple{+c, Tuple{+q, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{Tuple{lt, le}, mk}}}}}}}}:
      (i, (s, (c, (q, (e1, (e2, (e3, ((lt.up(a, p, q, lt), le.shift(a, p, q, few, le)), mk))))))))

def steps.few(+max: Nat, a: Nat, +p: Nat, few: Gc.Le(a, 2n), h: Gc.Lt(p, Sn.Code.steps())) -> Gc.Lt(Nat.add(a, p), Nat.add(3n, Gc.Steps(max))):
  match a:
    case 0n:
      K.le.lt(p, 3n+Gc.Steps(max), K.le.trans(1n+p, 1n+Gc.Steps(max), 3n+Gc.Steps(max), K.lt.le(p, 1n+Gc.Steps(max), code.few(max, p, h)), Sh.le.up(2n, 1n+Gc.Steps(max))))
    case 1n:
      K.le.lt(p, 2n+Gc.Steps(max), K.le.trans(1n+p, 1n+Gc.Steps(max), 2n+Gc.Steps(max), K.lt.le(p, 1n+Gc.Steps(max), code.few(max, p, h)), Sh.le.up(1n, 1n+Gc.Steps(max))))
    case 2n:
      code.few(max, p, h)
    case 3n+(+a1):
      K.ff(Gc.Lt(Nat.add(3n+a1, p), Nat.add(3n, Gc.Steps(max))), few)

def shift.more(+x: Ss.Fix, +a: Nat, +p: Nat, +r: Nt.Res, few: Gc.Le(a, 2n), h: Ss.Ends.more(Sn.Code.steps(), p, r)) -> Ss.Ends.more(Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), Nat.add(a, p), r):
  match h:
    case Tuple{e, lt}:
      (e, steps.few(Ss.Fix.max(x), a, p, few, lt))

# the code runs after a <= 2 steps
def ends.shift(+x: Ss.Fix, +a: Nat, +p: Nat, +t: Fl.Step, +r: Nt.Res, +few: Gc.Le(a, 2n), h: Ss.Ends(x, Sn.Code.steps(), 1n, p, t, r)) -> Ss.Ends(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))), 3n, Nat.add(a, p), t, r):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{e}}}:
      Inr{Inr{Inl{shift.more(x, a, p, r, few, e)}}}
    case Inr{Inr{Inr{Inl{e}}}}:
      Inr{Inr{Inr{Inl{e}}}}
    case Inr{Inr{Inr{Inr{e}}}}:
      Inr{Inr{Inr{Inr{shift.call(x, a, p, t, r, few, e)}}}}
