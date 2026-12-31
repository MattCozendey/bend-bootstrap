# The words behind the machine are past the first 128
# ===================================================
#
# The premise Far of ./spots.bend, for the slice of a lane. two: how large the frames are.

import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./floats/numbers.bend as Fn
import ./group.bend as Sl
import ./spots.bend as Sp

def next(+n: Nat) -> {U32.inc(Gr.U(n)) == Gr.U(1n+n) : U32}:
  %N.u32.from(n) : {U32.inc(_) == Gr.U(1n+n) : U32}
  N.u32.from(1n+n)

def le(+a: Nat, +b: Nat, ha: Fn.Fits(a), hb: Fn.Fits(b), h: Li.Le(a, b)) -> {U32.is_le(Gr.U(a), Gr.U(b)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(Gr.U(a), Gr.U(b)), Nat.is_le(a, b), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), Fn.cmp(a, b, ha, hb)), h)

# r: how far the first of them is past the first 128
def far.of(n: Nat, +j: Nat, +r: Nat, +t: Nat, +ft: Fn.Fits(t), +h: Li.Le(Nat.add(Nat.add(Nat.add(128n, r), j), n), t)) -> Sp.Far(n, Gr.U(j), Gr.U(Nat.add(128n, r))):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +x = Nat.add(Nat.add(128n, r), j)
      +l = {Li.lin([r, j, p, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (h, {==})) : Li.Le(x, t)}
      ((%Equal.sym(U32, U32.add(Gr.U(Nat.add(128n, r)), Gr.U(j)), Gr.U(x), Gr.add.nat(Nat.add(128n, r), j)) : {U32.is_le(128, _) == True{} : Bool};
          le(128n, x, {==}, N.fits.le(Nu.n32(), x, t, l, ft), Li.lin([r, j], Nil{}, Li.Ex.k{128n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==}))),
        (%Equal.sym(U32, U32.inc(Gr.U(j)), Gr.U(1n+j), next(j)) : Sp.Far(p, _, Gr.U(Nat.add(128n, r)));
          far.of(p, 1n+j, r, t, ft, Li.lin([r, j, p, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (h, {==})))))

# LEMMA: when the size of a slice is a word
def far(+two: Nat, +f: Fn.Fits(Sl.Slice.size(two))) -> Sp.Far(128n, 0, Gr.U(Sl.Slice.links(two))):
  +r = Nat.mul(32n, two)
  far.of(128n, 0n, r, Sl.Slice.size(two), f, Li.lin([r], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}, Li.Ex.k{128n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}}, {==}, {==}))
