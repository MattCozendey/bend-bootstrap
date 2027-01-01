import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_solo.bend as So
import ./lanes_solo_turn.bend as Ot
import ../../Machine/proofs/left.bend as Lf
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_behind.bend as Bd

# Behind the machine
# ==================
#
# For Ends.law. LEMMA behind: a turn of the first module writes none of the words of control behind the machine of the lane, to the end of control

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def room(b: Nat, a: Nat, +p: Nat, h: Gc.Lt(p, Nat.sub(a, b))) -> Gc.Lt(Nat.add(b, p), a):
  match b a:
    case 0n 0n:
      h
    case 0n 1n+c:
      h
    case 1n++d 0n:
      K.lt.zero(Gc.Lt(Nat.add(1n+d, p), 0n), p, h)
    case 1n+d 1n+c:
      room(d, c, p, h)

def past(+two: Nat, +f: Ac.Fits(two), +n: U32, +p: Nat, l: Gc.Lt(Nat.add(Sl.Slice.links(two), p), U32.to_nat(n))) -> Ot.Off(Fi.Writes(Gr.U(two), Gr.U(Nat.add(Sl.Slice.links(two), p)))):
  +i = {Nat.add(Sl.Slice.links(two), p) : Nat}
  +fi = {Nm.fits.le(Nu.n32(), i, U32.to_nat(n), K.le.trans(i, 1n+i, U32.to_nat(n), K.le.succ(i, i, K.le.refl(i)), K.lt.le(i, U32.to_nat(n), l)), Na.to.fits(n)) : Fn.Fits(i)}
  Ot.and.off(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], Gr.U(i))), Ls.Under(Gr.U(two), Gr.U(i)), (%Nm.u32.from(two) : Lf.Past(_, Gr.U(i)); Bd.past(two, i, Ot.two.fits(two, f), fi, K.le.add(Sl.Slice.links(two), p))))

def words(k: Nat, +two: Nat, +f: Ac.Fits(two), +n: U32, +vs: Ot.Vs(), +v: Mm.Buffers, +ws: Ot.Vs(), +w: Mm.Buffers, +run: Ot.Runs(vs, v, ws, w), +h: Yes(Fi.Touches.may(Gr.U(two), Ot.T0(vs, v))), +l: Gc.Le(k, Nat.sub(U32.to_nat(n), Sl.Slice.links(two)))) -> S.Words.both(k, v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +j = {Gr.U(Nat.add(Sl.Slice.links(two), p)) : U32}
      +t = {Nat.sub(U32.to_nat(n), Sl.Slice.links(two)) : Nat}
      (Equal.sym(Mu(), Me.Read(w, 0, j), Me.Read(v, 0, j), Ot.kept(Gr.U(two), vs, v, ws, w, run, h, j, past(two, f, n, p, room(Sl.Slice.links(two), U32.to_nat(n), p, K.le.lt(p, t, l))))), words(p, two, f, n, vs, v, ws, w, run, h, K.le.trans(p, 1n+p, t, K.le.succ(p, p, K.le.refl(p)), l)))

# LEMMA
def behind(+two: Nat, +f: Ac.Fits(two), +vs: Ot.Vs(), +v: Mm.Buffers, +ws: Ot.Vs(), +w: Mm.Buffers, +run: Ot.Runs(vs, v, ws, w), +h: Yes(Fi.Touches.may(Gr.U(two), Ot.T0(vs, v))), b: Lo.Big(v)) -> So.Behind.same(two, v, w):
  (+n, (+e, _)) = b
  (n, (e, words(Nat.sub(U32.to_nat(n), Sl.Slice.links(two)), two, f, n, vs, v, ws, w, run, h, K.le.refl(Nat.sub(U32.to_nat(n), Sl.Slice.links(two))))))
