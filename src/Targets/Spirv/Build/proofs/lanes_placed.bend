# A frame of the program is never 0
# =================================
#
# Placed of ./lanes_state.bend at a call: the frame is that of the depth 1, and a program that is loaded has frames so small that this is a word
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr
import ./lanes_now.bend as N

# how large the frames of a program are that is loaded: ProgEnv of ../../Link/proofs/contracts.bend
def Frames(+top: Nat) -> Data:
  Gc.And(Gc.Le(8n, top), {Nm.fits(Nu.n24(), top) == True{} : Bool})

def frames(q: Ss.Fix, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(q, ps, n, y, top, two, ms, v)) -> Frames(top):
  match q h:
    case Ss.Fix{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, Tuple{b, _}}}}}}}:
      (a, b)

def Top(g: N.Prog) -> Nat:
  match g:
    case N.Prog{_, _, _, top, _, _}:
      top

def Turn.top(t: N.Turn) -> Nat:
  match t:
    case N.Turn{g, _, _, _, _, _}:
      Top(g)

def loaded(t: N.Turn, +bs: Mm.Buffers, h: N.Loaded(t, bs)) -> Frames(Turn.top(t)):
  match t h:
    case N.Turn{N.Prog{+ps, +n, +y, +top, +two, +ms}, +q, _, _, _, _} Tuple{_, Tuple{a, _}}:
      frames(q, ps, n, y, top, two, ms, bs, a)

def most(+top: Nat, bank: Bool, +h: Gc.Le(8n, top)) -> Gc.Le(Fr.Fp(1n, top, bank), Q.times2(4n, top)):
  match bank:
    case False{}:
      Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.a{Li.E.k{Nu.n64()}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, (h, (h, (h, (h, (h, (h, (h, (h, Unit{})))))))), {==})
    case True{}:
      Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.a{Li.E.a{Li.E.k{Nu.n64()}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{0n}}}, Li.E.v{0n}}, Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, (h, (h, (h, (h, (h, (h, (h, (h, Unit{})))))))), {==})

def above(+n: Nat, h: Gc.Le(64n, n)) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n h:
    case 0n h:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+_ _:
      {==}

# LEMMA
def frame(+top: Nat, +bank: Bool, h: Frames(top)) -> {U32.is_eq(Gr.U(Fr.Fp(1n, top, bank)), 0) == False{} : Bool}:
  (+a, +b) = h
  +f = {Fn.small(Nu.n28(), Fr.Fp(1n, top, bank), {==}, Nm.fits.le(Nu.n28(), Fr.Fp(1n, top, bank), Q.times2(4n, top), most(top, bank, a), D.fits.times2(4n, Nu.n24(), top, b))) : Fn.Fits(Fr.Fp(1n, top, bank))}
  Equal.trans(Bool, U32.is_eq(Gr.U(Fr.Fp(1n, top, bank)), 0), Nat.is_eq(Fr.Fp(1n, top, bank), 0n), False{}, Fn.eq(Fr.Fp(1n, top, bank), 0n, f, {==}), above(Fr.Fp(1n, top, bank), Fr.fp.ge64(1n, top, bank)))

# LEMMA
def call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, +f: Frames(top), h: N.Call.at(n, ms, top, l, c, w, x, v, cs, s)) -> S.Placed(x):
  match x cs h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{_, _, _, _} Tuple{+bank, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+e, _}}, _}}}}:
      %Equal.sym(U32, fp, Gr.U(Fr.Fp(1n, top, bank)), e) : {U32.is_eq(_, 0) == False{} : Bool}
      frame(top, bank, f)

def calls(g: N.Prog, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +f: Frames(Top(g)), h: N.Prog.calls(g, l, c, w, x, v, cs, s)) -> S.Placed(x):
  match g f h:
    case N.Prog{_, +n, _, +top, _, +ms} +f h:
      call(n, ms, top, l, c, w, x, v, cs, s, f, h)
