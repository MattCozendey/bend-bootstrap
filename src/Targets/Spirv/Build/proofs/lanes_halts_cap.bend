# A word of the memory set to zero
# ================================
#
# Halt sets the cap word of the watched frames to zero before it looks at the memory, so the state at a stop is said of buffers with zero there. What they have else they had before.

import Base
import ../../../../Shared/proofs/num.bend as Nf
import ../../../../Shared/proofs/double.bend as D
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Gf
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../Machine/proofs/group.bend as Gp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Link/proofs/state.bend as Ls
import ../../../../Shared/proofs/nums.bend as Nu
import ./lanes_now.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Gt
import ./lanes_turn_keeps.bend as Tk
import ./lanes_quits_sets.bend as Qs
import ./lanes_next_notes.bend as Nn
import ./lanes_watch.bend as Wa
import ./lanes_make_numbers.bend as Mn
import ./lanes_halts_near.bend as Ne
import ./lanes_halts_move.bend as Mv
import ./lanes_clean_code.bend as Cc

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# a: the word, w: the buffers
def Out(+a: Nat, +w: Bs()) -> Bs():
  St.After(Nn.Two(a, 0, 0), w)

def Can(+a: Nat, +w: Bs()) -> Data:
  St.There(Nn.Two(a, 0, 0), w)

def low(+a: Nat, +w: Bs(), +i: U32, +t: Can(a, w)) -> {Me.Read(Out(a, w), 0, i) == Me.Read(w, 0, i) : Mu()}:
  St.kept(Nn.Two(a, 0, 0), w, 0, i, t, {==})

def same.two(+a: Nat, +w: Bs(), +t: Can(a, w)) -> Sc.Buffer.same(Out(a, w), w, 2):
  Tk.after.same(Nn.Two(a, 0, 0), w, 2, ({==}, ({==}, Unit{})), t)

def same.three(+a: Nat, +w: Bs(), +t: Can(a, w)) -> Sc.Buffer.same(Out(a, w), w, 3):
  Tk.after.same(Nn.Two(a, 0, 0), w, 3, ({==}, ({==}, Unit{})), t)

def size(+a: Nat, +w: Bs(), +c: U32, +t: Can(a, w)) -> {W.Size(Out(a, w), c) == W.Size(w, c) : Mu()}:
  St.after.size(Nn.Two(a, 0, 0), w, c, t)

def not.word(+a: Nat, +i: Nat, +l: Gc.Le(2n+Nat.double(a), i), +f: Fn.Fits(i)) -> {St.Not(Nn.Two(a, 0, 0), 1, Gr.U(i)) == True{} : Bool}:
  +x = Gr.U(i)
  %Equal.sym(U32, U32.add(Ls.At(a), 1), Gr.U(1n+Nat.double(a)), Ls.at.next.u(a)) : {Bool.and(Bool.not(U32.is_eq(_, x)), Bool.and(Bool.not(U32.is_eq(Ls.At(a), x)), True{})) == True{} : Bool}
  %Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a)) : {Bool.and(Bool.not(U32.is_eq(Gr.U(1n+Nat.double(a)), x)), Bool.and(Bool.not(U32.is_eq(_, x)), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+Nat.double(a)), x), False{}, Qs.low(1n+Nat.double(a), i, l, f)) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(Gr.U(Nat.double(a)), x)), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(Nat.double(a)), x), False{}, Qs.low(Nat.double(a), i, K.le.trans(1n+Nat.double(a), 2n+Nat.double(a), i, K.le.right(1n, 1n+Nat.double(a)), l), f)) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

# the words behind it
def words(n: Nat, +a: Nat, +w: Bs(), +i: Nat, +l: Gc.Le(2n+Nat.double(a), i), +f: Fn.Fits(Nat.add(i, n)), +t: Can(a, w)) -> S.Words.both(n, w, 1, i, Out(a, w), 1, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +fp = {Nf.fits.le(Nu.n32(), Nat.add(i, p), Nat.add(i, 1n+p), (%Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), K.add.succ(i, p)) : Gc.Le(Nat.add(i, p), _); K.le.right(1n, Nat.add(i, p))), f) : Fn.Fits(Nat.add(i, p))}
      (Equal.sym(Mu(), Me.Read(Out(a, w), 1, Gr.U(Nat.add(i, p))), Me.Read(w, 1, Gr.U(Nat.add(i, p))), St.kept(Nn.Two(a, 0, 0), w, 1, Gr.U(Nat.add(i, p)), t, not.word(a, Nat.add(i, p), K.le.trans(2n+Nat.double(a), i, Nat.add(i, p), l, K.le.add(i, p)), fp))),
        words(p, a, w, i, l, fp, t))

def links(js: List<&2, U32>, +a: Nat, +w: Bs(), +two: Nat, +t: Can(a, w)) -> E.Links.same(js, w, Out(a, w), two):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, rest}:
      (low(a, w, U32.add(Gr.U(Gp.Slice.links(two)), i), t), links(rest, a, w, two, t))

def ctl(+a: Nat, +w: Bs(), +t: Can(a, w)) -> Ne.Ctl(w, Out(a, w)):
  (low(a, w, 63, t), (low(a, w, 62, t), (low(a, w, 61, t), (low(a, w, 60, t), (low(a, w, 59, t), (low(a, w, 58, t), (low(a, w, 57, t), (low(a, w, 56, t), (low(a, w, 55, t), (low(a, w, 54, t), (low(a, w, 53, t), (low(a, w, 52, t), (low(a, w, 51, t), (low(a, w, 50, t), (low(a, w, 49, t), (low(a, w, 48, t), (low(a, w, 47, t), (low(a, w, 46, t), (low(a, w, 45, t), (low(a, w, 44, t), (low(a, w, 43, t), (low(a, w, 42, t), (low(a, w, 41, t), (low(a, w, 40, t), (low(a, w, 39, t), (low(a, w, 38, t), (low(a, w, 37, t), (low(a, w, 36, t), (low(a, w, 35, t), (low(a, w, 34, t), (low(a, w, 33, t), (low(a, w, 32, t), (low(a, w, 31, t), (low(a, w, 30, t), (low(a, w, 29, t), (low(a, w, 28, t), (low(a, w, 27, t), (low(a, w, 26, t), (low(a, w, 25, t), (low(a, w, 24, t), (low(a, w, 23, t), (low(a, w, 22, t), (low(a, w, 21, t), (low(a, w, 20, t), (low(a, w, 19, t), (low(a, w, 18, t), (low(a, w, 17, t), (low(a, w, 16, t), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))

def far.fits(+t: Nat, +h: Mn.Near(t)) -> Fn.Fits(Nat.double(t)):
  +q = Nat.double(Nat.double(Nat.double(t)))
  Nf.fits.le(Nu.n32(), Nat.double(t), Nat.add(q, U32.to_nat(65535)), K.le.trans(Nat.double(t), q, Nat.add(q, U32.to_nat(65535)), K.le.trans(Nat.double(t), Nat.double(Nat.double(t)), q, Ti.double.le(Nat.double(t)), Ti.double.le(Nat.double(Nat.double(t)))), K.le.add(q, U32.to_nat(65535))), Mn.near.fits(t, h))

def region.fits(+y: Rt.Layout, +b: Nat, +far: Nat, +nf: Mn.Near(far), +lo: Gc.Le(Rt.Layout.old(y), far), +bf: Gc.Le(b, far)) -> Fn.Fits(Nat.add(Nat.double(Rt.Layout.old(y)), Nat.double(E.Below(y, b)))):
  +o = Rt.Layout.old(y)
  +k = E.Below(y, b)
  %D.double.add(o, k) : Fn.Fits(_)
  Nf.fits.le(Nu.n32(), Nat.double(Nat.add(o, k)), Nat.double(far), Gf.le.double(Nat.add(o, k), far, (%K.add.comm(k, o) : Gc.Le(_, far); E.part.le(o, b, far, bf, lo, M.le.or(o, b)))), far.fits(far, nf))

# LEMMA: the words of the memory that are behind the watched frames
def regions(+y: Rt.Layout, +a: Nat, +w: Bs(), +far: Nat, +nf: Mn.Near(far), +la: Gc.Le(1n+a, Rt.Layout.old(y)), +lo: Gc.Le(Rt.Layout.old(y), far), +t: Can(a, w)) -> Mv.Regions(y, w, Out(a, w), far):
  +b => bf => words(Nat.double(E.Below(y, b)), a, w, Nat.double(Rt.Layout.old(y)), Gf.le.double(1n+a, Rt.Layout.old(y), la), region.fits(y, b, far, nf, lo, bf), t)
