# The loop of the lane at the call comes to its end in the passes that are left
# =============================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_ends.bend as Pe
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/passes_code.bend as P
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_pass.bend as Bp
import ./lanes_call_knows.bend as Kn
import ./lanes_lane_proof.bend as Lp

def Vs() -> Data:
  List<&2, U32>

def among(+zs: Vs(), +x: U32, +h: S.Vars.has(zs, G.Late.var(), x), +e: {P.Among([0, 1, 2], Some{x}) == True{} : Bool}) -> Ps.May(zs):
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, zs, G.Late.var(), 0), Some{x}, h) : Pa.Yes(P.Among([0, 1, 2], _))
  e

def may(+md: U32, +zs: Vs(), h: Kn.Late(md, zs)) -> Ps.May(zs):
  match h:
    case Inl{+a}:
      among(zs, 0, a, {==})
    case Inr{Tuple{_, +a}}:
      among(zs, 2, a, {==})

def rounds(+two: Nat, +i: U32, +n: Nat, +le: Gc.Le(1n+Bl.Left(two, i), n)) -> Gc.Le(Ps.Rounds(Nat.add(2n, U32.to_nat(i)), two), n):
  +a = U32.to_nat(i)
  Li.lin([a, two, n], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}}, Li.Ex.v{2n}, {==}, (le, {==}))

# LEMMA
def ends(+n: Nat, +two: Nat, +i: U32, +md: U32, +zs: Vs(), +ds: Mm.Buffers, +f: Pc.Fits(Nat.add(8n, Ps.Two(two))), +le: Gc.Le(1n+Bl.Left(two, i), n), +ht: S.Vars.has(zs, Ma.Two(), Gr.U(two)), +hl: S.Vars.has(zs, Ma.Left(), i), +hs: S.Vars.has(zs, G.Stage(), 0), +la: Kn.Late(md, zs)) ->
  Lp.Fine(n, 0, Me.St{zs, ds}) -> S.Yes(Maybe.is_some(&2, Me.St, Lp.Loop(n, 0, Me.St{zs, ds}))):
  fine => Pe.ends(n, 0, zs, ds, two, f, fine, Inr{(ht, (i, (hl, Inl{(may(md, zs, la), Inr{Inr{Inl{(hs, rounds(two, i, n, le))}}})})))})

# the loop of the two readings is the same one
def loop(+n: Nat, +zs: Vs(), +ds: Mm.Buffers) -> {Lp.Loop(n, 0, Me.St{zs, ds}) == Bp.Loop(n, zs, ds) : Maybe<&2, Me.St>}:
  {==}
