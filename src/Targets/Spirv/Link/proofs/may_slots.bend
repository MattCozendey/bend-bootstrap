import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_arrays.bend as Ar
import ../../Machine/proofs/may_answer.bend as Am
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_wide.bend as Mw
import ../../Machine/proofs/may_start.bend as Mst
import ../../Machine/proofs/starts.bend as Be
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ./state.bend as St
import ./frames.bend as Fr
import ./writes.bend as Wr
import ./step.bend as Sp
import ./rel.bend as Re
import ../../../../Compiler/Native/impl.bend as Nt

# The slots of control that a linked program may touch
# ====================================================
#
# Slot q is the words 2 * q and 2 * q + 1. My.Loads and My.Puts leave out the slots 0, 1, 23 and 24 (./state.bend has the registers from 8 on, the calls from 32 on and the
# frames from 64 on), and My.Puts what comes after the frames.

def Fits(x: Nat) -> Data:
  {N.fits(Nms.n32(), x) == True{} : Bool}

# the word i is none that the host or the end of a dispatch has to do with. It may be the word 34 or 38
def Wide(+i: U32) -> Bool:
  Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)) && Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i))

def Wides(+i: U32) -> Bool:
  Wide(i) && Wide(U32.add(i, 1))

def Off(+c: Nat, +x: Nat) -> Data:
  {U32.is_eq(Gr.U(c), Gr.U(x)) == False{} : Bool}

def below(+c: Nat, +x: Nat, +fc: Fits(c), +fx: Fits(x), h: Li.Le(1n+c, x)) -> Off(c, x):
  Equal.trans(Bool, U32.is_eq(Gr.U(c), Gr.U(x)), Nat.is_eq(c, x), False{}, Nu.eq(c, x, fc, fx), K.lt.ne(c, x, K.le.lt(c, x, h)))

def ne.over(x: Nat, c: Nat, h: {Nat.is_lt(x, c) == True{} : Bool}) -> {Nat.is_eq(c, x) == False{} : Bool}:
  match x c:
    case +x0 0n:
      K.lt.zero({Nat.is_eq(0n, x0) == False{} : Bool}, x0, h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      ne.over(p, q, h)

def above(+c: Nat, +x: Nat, +fc: Fits(c), +fx: Fits(x), h: Li.Le(1n+x, c)) -> Off(c, x):
  Equal.trans(Bool, U32.is_eq(Gr.U(c), Gr.U(x)), Nat.is_eq(c, x), False{}, Nu.eq(c, x, fc, fx), ne.over(x, c, K.le.lt(x, c, h)))

def first(+x: Nat, h1: Off(1n, x), h3: Off(3n, x), h46: Off(46n, x), h47: Off(47n, x), h48: Off(48n, x), h49: Off(49n, x)) -> My.Yes(Bool.not(My.Among([1, 3, 46, 47, 48, 49], Gr.U(x)))):
  %Equal.sym(Bool, U32.is_eq(1, Gr.U(x)), False{}, h1) : {Bool.not(_ || (U32.is_eq(3, Gr.U(x)) || (U32.is_eq(46, Gr.U(x)) || (U32.is_eq(47, Gr.U(x)) || (U32.is_eq(48, Gr.U(x)) || (U32.is_eq(49, Gr.U(x)) || False{})))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(3, Gr.U(x)), False{}, h3) : {Bool.not(_ || (U32.is_eq(46, Gr.U(x)) || (U32.is_eq(47, Gr.U(x)) || (U32.is_eq(48, Gr.U(x)) || (U32.is_eq(49, Gr.U(x)) || False{}))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(46, Gr.U(x)), False{}, h46) : {Bool.not(_ || (U32.is_eq(47, Gr.U(x)) || (U32.is_eq(48, Gr.U(x)) || (U32.is_eq(49, Gr.U(x)) || False{})))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(47, Gr.U(x)), False{}, h47) : {Bool.not(_ || (U32.is_eq(48, Gr.U(x)) || (U32.is_eq(49, Gr.U(x)) || False{}))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(48, Gr.U(x)), False{}, h48) : {Bool.not(_ || (U32.is_eq(49, Gr.U(x)) || False{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(49, Gr.U(x)), False{}, h49) : {Bool.not(_ || False{}) == True{} : Bool}
  {==}

def after(+x: Nat, h4: Off(4n, x), h5: Off(5n, x), h2: Off(2n, x), h6: Off(6n, x), h7: Off(7n, x), h8: Off(8n, x), h9: Off(9n, x), h10: Off(10n, x), h0: Off(0n, x), h11: Off(11n, x), h12: Off(12n, x), h13: Off(13n, x), h14: Off(14n, x), h15: Off(15n, x), h52: Off(52n, x), h53: Off(53n, x)) -> My.Yes(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x)))):
  %Equal.sym(Bool, U32.is_eq(4, Gr.U(x)), False{}, h4) : {Bool.not(_ || (U32.is_eq(5, Gr.U(x)) || (U32.is_eq(2, Gr.U(x)) || (U32.is_eq(6, Gr.U(x)) || (U32.is_eq(7, Gr.U(x)) || (U32.is_eq(8, Gr.U(x)) || (U32.is_eq(9, Gr.U(x)) || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))))))))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(5, Gr.U(x)), False{}, h5) : {Bool.not(_ || (U32.is_eq(2, Gr.U(x)) || (U32.is_eq(6, Gr.U(x)) || (U32.is_eq(7, Gr.U(x)) || (U32.is_eq(8, Gr.U(x)) || (U32.is_eq(9, Gr.U(x)) || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))))))))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(2, Gr.U(x)), False{}, h2) : {Bool.not(_ || (U32.is_eq(6, Gr.U(x)) || (U32.is_eq(7, Gr.U(x)) || (U32.is_eq(8, Gr.U(x)) || (U32.is_eq(9, Gr.U(x)) || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))))))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(6, Gr.U(x)), False{}, h6) : {Bool.not(_ || (U32.is_eq(7, Gr.U(x)) || (U32.is_eq(8, Gr.U(x)) || (U32.is_eq(9, Gr.U(x)) || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))))))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(7, Gr.U(x)), False{}, h7) : {Bool.not(_ || (U32.is_eq(8, Gr.U(x)) || (U32.is_eq(9, Gr.U(x)) || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(8, Gr.U(x)), False{}, h8) : {Bool.not(_ || (U32.is_eq(9, Gr.U(x)) || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(9, Gr.U(x)), False{}, h9) : {Bool.not(_ || (U32.is_eq(10, Gr.U(x)) || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(10, Gr.U(x)), False{}, h10) : {Bool.not(_ || (U32.is_eq(0, Gr.U(x)) || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(0, Gr.U(x)), False{}, h0) : {Bool.not(_ || (U32.is_eq(11, Gr.U(x)) || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(11, Gr.U(x)), False{}, h11) : {Bool.not(_ || (U32.is_eq(12, Gr.U(x)) || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(12, Gr.U(x)), False{}, h12) : {Bool.not(_ || (U32.is_eq(13, Gr.U(x)) || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(13, Gr.U(x)), False{}, h13) : {Bool.not(_ || (U32.is_eq(14, Gr.U(x)) || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(14, Gr.U(x)), False{}, h14) : {Bool.not(_ || (U32.is_eq(15, Gr.U(x)) || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{})))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(15, Gr.U(x)), False{}, h15) : {Bool.not(_ || (U32.is_eq(52, Gr.U(x)) || (U32.is_eq(53, Gr.U(x)) || False{}))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(52, Gr.U(x)), False{}, h52) : {Bool.not(_ || (U32.is_eq(53, Gr.U(x)) || False{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(53, Gr.U(x)), False{}, h53) : {Bool.not(_ || False{}) == True{} : Bool}
  {==}

# a word from 54 on
def pages.far(+x: Nat, +fx: Fits(x), +h: Li.Le(54n, x)) -> My.Yes(Wide(Gr.U(x))):
  K.and.i(Bool.not(My.Among([1, 3, 46, 47, 48, 49], Gr.U(x))), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x))), first(x, below(1n, x, {==}, fx, K.le.trans(2n, 54n, x, {==}, h)), below(3n, x, {==}, fx, K.le.trans(4n, 54n, x, {==}, h)), below(46n, x, {==}, fx, K.le.trans(47n, 54n, x, {==}, h)),
    below(47n, x, {==}, fx, K.le.trans(48n, 54n, x, {==}, h)), below(48n, x, {==}, fx, K.le.trans(49n, 54n, x, {==}, h)), below(49n, x, {==}, fx, K.le.trans(50n, 54n, x, {==}, h))), after(x, below(4n, x, {==}, fx, K.le.trans(5n, 54n, x, {==}, h)), below(5n, x, {==}, fx, K.le.trans(6n, 54n, x, {==}, h)), below(2n, x, {==}, fx, K.le.trans(3n, 54n, x, {==}, h)), below(6n, x, {==}, fx, K.le.trans(7n, 54n, x, {==}, h)), below(7n, x, {==}, fx, K.le.trans(8n, 54n, x, {==}, h)), below(8n, x, {==}, fx, K.le.trans(9n, 54n, x, {==}, h)), below(9n, x, {==}, fx, K.le.trans(10n, 54n, x, {==}, h)), below(10n, x, {==}, fx, K.le.trans(11n, 54n, x, {==}, h)), below(0n, x, {==}, fx, K.le.trans(1n, 54n, x, {==}, h)), below(11n, x, {==}, fx, K.le.trans(12n, 54n, x, {==}, h)), below(12n, x, {==}, fx, K.le.trans(13n, 54n, x, {==}, h)), below(13n, x, {==}, fx, K.le.trans(14n, 54n, x, {==}, h)), below(14n, x, {==}, fx, K.le.trans(15n, 54n, x, {==}, h)), below(15n, x, {==}, fx, K.le.trans(16n, 54n, x, {==}, h)), below(52n, x, {==}, fx, K.le.trans(53n, 54n, x, {==}, h)), below(53n, x, {==}, fx, h)))

# a word from 16 to 45
def pages.near(+x: Nat, +h: Li.Le(16n, x), +g: Li.Le(1n+x, 46n)) -> My.Yes(Wide(Gr.U(x))):
  +fx = N.fits.le(Nms.n32(), x, 46n, K.le.trans(x, 1n+x, 46n, K.le.succ(x, x, K.le.refl(x)), g), {==})
  K.and.i(Bool.not(My.Among([1, 3, 46, 47, 48, 49], Gr.U(x))), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x))), first(x, below(1n, x, {==}, fx, K.le.trans(2n, 16n, x, {==}, h)), below(3n, x, {==}, fx, K.le.trans(4n, 16n, x, {==}, h)), above(46n, x, {==}, fx, g),
    above(47n, x, {==}, fx, K.le.trans(1n+x, 46n, 47n, g, {==})), above(48n, x, {==}, fx, K.le.trans(1n+x, 46n, 48n, g, {==})), above(49n, x, {==}, fx, K.le.trans(1n+x, 46n, 49n, g, {==}))), after(x, below(4n, x, {==}, fx, K.le.trans(5n, 16n, x, {==}, h)), below(5n, x, {==}, fx, K.le.trans(6n, 16n, x, {==}, h)), below(2n, x, {==}, fx, K.le.trans(3n, 16n, x, {==}, h)), below(6n, x, {==}, fx, K.le.trans(7n, 16n, x, {==}, h)), below(7n, x, {==}, fx, K.le.trans(8n, 16n, x, {==}, h)), below(8n, x, {==}, fx, K.le.trans(9n, 16n, x, {==}, h)), below(9n, x, {==}, fx, K.le.trans(10n, 16n, x, {==}, h)), below(10n, x, {==}, fx, K.le.trans(11n, 16n, x, {==}, h)), below(0n, x, {==}, fx, K.le.trans(1n, 16n, x, {==}, h)), below(11n, x, {==}, fx, K.le.trans(12n, 16n, x, {==}, h)), below(12n, x, {==}, fx, K.le.trans(13n, 16n, x, {==}, h)), below(13n, x, {==}, fx, K.le.trans(14n, 16n, x, {==}, h)), below(14n, x, {==}, fx, K.le.trans(15n, 16n, x, {==}, h)), below(15n, x, {==}, fx, K.le.trans(16n, 16n, x, {==}, h)), above(52n, x, {==}, fx, K.le.trans(1n+x, 46n, 52n, g, {==})), above(53n, x, {==}, fx, K.le.trans(1n+x, 46n, 53n, g, {==}))))

def not.pages(+c: Nat, +x: Nat, h: Off(c, x)) -> My.Yes(Bool.not(U32.is_eq(Gr.U(c), Gr.U(x)))):
  %Equal.sym(Bool, U32.is_eq(Gr.U(c), Gr.U(x)), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# those that are not the word 34 or 38
def reads.of(+x: Nat, +r: My.Yes(Wide(Gr.U(x))), h: Off(34n, x), g: Off(38n, x)) -> My.Yes(My.Reads(Gr.U(x))):
  K.and.i(Bool.not(My.Among([1, 3, 46, 47, 48, 49], Gr.U(x))), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x))) && (Bool.not(U32.is_eq(34, Gr.U(x))) && Bool.not(U32.is_eq(38, Gr.U(x)))), K.and.l(Bool.not(My.Among([1, 3, 46, 47, 48, 49], Gr.U(x))), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x))), r),
    K.and.i(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x))), Bool.not(U32.is_eq(34, Gr.U(x))) && Bool.not(U32.is_eq(38, Gr.U(x))), K.and.r(Bool.not(My.Among([1, 3, 46, 47, 48, 49], Gr.U(x))), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], Gr.U(x))), r), K.and.i(Bool.not(U32.is_eq(34, Gr.U(x))), Bool.not(U32.is_eq(38, Gr.U(x))), not.pages(34n, x, h), not.pages(38n, x, g))))

def reads.far(+x: Nat, +fx: Fits(x), +h: Li.Le(54n, x)) -> My.Yes(My.Reads(Gr.U(x))):
  reads.of(x, pages.far(x, fx, h), below(34n, x, {==}, fx, K.le.trans(35n, 54n, x, {==}, h)), below(38n, x, {==}, fx, K.le.trans(39n, 54n, x, {==}, h)))

# a word from 16 to 33
def reads.first(+x: Nat, +h: Li.Le(16n, x), +g: Li.Le(1n+x, 34n)) -> My.Yes(My.Reads(Gr.U(x))):
  +fx = N.fits.le(Nms.n32(), x, 34n, K.le.trans(x, 1n+x, 34n, K.le.succ(x, x, K.le.refl(x)), g), {==})
  reads.of(x, pages.near(x, h, K.le.trans(1n+x, 34n, 46n, g, {==})), above(34n, x, {==}, fx, g), above(38n, x, {==}, fx, K.le.trans(1n+x, 34n, 38n, g, {==})))

# a word from 39 to 45
def reads.second(+x: Nat, +h: Li.Le(39n, x), +g: Li.Le(1n+x, 46n)) -> My.Yes(My.Reads(Gr.U(x))):
  +fx = N.fits.le(Nms.n32(), x, 46n, K.le.trans(x, 1n+x, 46n, K.le.succ(x, x, K.le.refl(x)), g), {==})
  reads.of(x, pages.near(x, K.le.trans(16n, 39n, x, {==}, h), g), below(34n, x, {==}, fx, K.le.trans(35n, 39n, x, {==}, h)), below(38n, x, {==}, fx, h))

# What a turn may read
# --------------------

# both words from i on
def Free(+i: U32) -> Bool:
  My.Reads(i) && My.Reads(U32.add(i, 1))

# a slot from 27 on
def loads(+q: Nat, +f: {N.fits(Nms.n31(), q) == True{} : Bool}, +h: Li.Le(27n, q)) -> My.Yes(Free(St.At(q))):
  K.and.i(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(My.Reads(_));
     reads.far(Nat.double(q), Q.fits.double(q, Nms.n31(), f), Li.le([q], [Li.Two{Li.E.k{27n}, Li.E.v{0n}}, Li.Two{Li.E.k{27n}, Li.E.v{0n}}], Li.E.k{54n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(My.Reads(_));
     reads.far(1n+Nat.double(q), Q.fits.bit(True{}, q, Nms.n31(), f), Li.le([q], [Li.Two{Li.E.k{27n}, Li.E.v{0n}}, Li.Two{Li.E.k{27n}, Li.E.v{0n}}], Li.E.k{54n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}))))

# a slot from 8 to 22, with the words 34 and 38
def pages.low(+q: Nat, +h: Li.Le(8n, q), +g: Li.Le(1n+q, 23n)) -> My.Yes(Wides(St.At(q))):
  K.and.i(Wide(St.At(q)), Wide(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(Wide(_));
     pages.near(Nat.double(q), Li.le([q], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{16n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}),
       Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{46n}, (g, (g, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(Wide(_));
     pages.near(1n+Nat.double(q), Li.le([q], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{16n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}),
       Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{46n}, (g, (g, Unit{})), {==}))))

# a slot from 8 to 16
def loads.first(+q: Nat, +h: Li.Le(8n, q), +g: Li.Le(1n+q, 17n)) -> My.Yes(Free(St.At(q))):
  K.and.i(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(My.Reads(_));
     reads.first(Nat.double(q), Li.le([q], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{16n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}),
       Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{34n}, (g, (g, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(My.Reads(_));
     reads.first(1n+Nat.double(q), Li.le([q], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{16n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}),
       Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{17n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{34n}, (g, (g, Unit{})), {==}))))

# a slot from 20 to 22
def loads.second(+q: Nat, +h: Li.Le(20n, q), +g: Li.Le(1n+q, 23n)) -> My.Yes(Free(St.At(q))):
  K.and.i(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(My.Reads(_));
     reads.second(Nat.double(q), Li.le([q], [Li.Two{Li.E.k{20n}, Li.E.v{0n}}, Li.Two{Li.E.k{20n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}),
       Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{46n}, (g, (g, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(My.Reads(_));
     reads.second(1n+Nat.double(q), Li.le([q], [Li.Two{Li.E.k{20n}, Li.E.v{0n}}, Li.Two{Li.E.k{20n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}),
       Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{46n}, (g, (g, Unit{})), {==}))))

# What it may write
# -----------------

# none of the registers that only the start of the program writes, nor the word 5, nor the place of the call at the depth 0, which only Turn.out writes
def Stay(+i: U32) -> Bool:
  Bool.not(My.Among(Ls.Fixed(), i))

def Stays(+i: U32) -> Bool:
  Stay(i) && Stay(U32.add(i, 1))

def stay.of(+x: Nat, h40: Off(40n, x), h41: Off(41n, x), h54: Off(54n, x), h55: Off(55n, x), h5: Off(5n, x), h64: Off(64n, x), h65: Off(65n, x)) -> My.Yes(Stay(Gr.U(x))):
  %Equal.sym(Bool, U32.is_eq(40, Gr.U(x)), False{}, h40) : {Bool.not(_ || (U32.is_eq(41, Gr.U(x)) || (U32.is_eq(54, Gr.U(x)) || (U32.is_eq(55, Gr.U(x)) || (U32.is_eq(5, Gr.U(x)) || (U32.is_eq(64, Gr.U(x)) || (U32.is_eq(65, Gr.U(x)) || False{}))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(41, Gr.U(x)), False{}, h41) : {Bool.not(_ || (U32.is_eq(54, Gr.U(x)) || (U32.is_eq(55, Gr.U(x)) || (U32.is_eq(5, Gr.U(x)) || (U32.is_eq(64, Gr.U(x)) || (U32.is_eq(65, Gr.U(x)) || False{})))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(54, Gr.U(x)), False{}, h54) : {Bool.not(_ || (U32.is_eq(55, Gr.U(x)) || (U32.is_eq(5, Gr.U(x)) || (U32.is_eq(64, Gr.U(x)) || (U32.is_eq(65, Gr.U(x)) || False{}))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(55, Gr.U(x)), False{}, h55) : {Bool.not(_ || (U32.is_eq(5, Gr.U(x)) || (U32.is_eq(64, Gr.U(x)) || (U32.is_eq(65, Gr.U(x)) || False{})))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(5, Gr.U(x)), False{}, h5) : {Bool.not(_ || (U32.is_eq(64, Gr.U(x)) || (U32.is_eq(65, Gr.U(x)) || False{}))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(64, Gr.U(x)), False{}, h64) : {Bool.not(_ || (U32.is_eq(65, Gr.U(x)) || False{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(65, Gr.U(x)), False{}, h65) : {Bool.not(_ || False{}) == True{} : Bool}
  {==}

# a word from 66 on
def stay.far(+x: Nat, +fx: Fits(x), +h: Li.Le(66n, x)) -> My.Yes(Stay(Gr.U(x))):
  stay.of(x, below(40n, x, {==}, fx, K.le.trans(41n, 66n, x, {==}, h)), below(41n, x, {==}, fx, K.le.trans(42n, 66n, x, {==}, h)), below(54n, x, {==}, fx, K.le.trans(55n, 66n, x, {==}, h)), below(55n, x, {==}, fx, K.le.trans(56n, 66n, x, {==}, h)), below(5n, x, {==}, fx, K.le.trans(6n, 66n, x, {==}, h)), below(64n, x, {==}, fx, K.le.trans(65n, 66n, x, {==}, h)), below(65n, x, {==}, fx, h))

# a slot from 33 on
def stays.far(+q: Nat, +f: {N.fits(Nms.n31(), q) == True{} : Bool}, +h: Li.Le(33n, q)) -> My.Yes(Stays(St.At(q))):
  K.and.i(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(Stay(_));
     stay.far(Nat.double(q), Q.fits.double(q, Nms.n31(), f), Li.le([q], [Li.Two{Li.E.k{33n}, Li.E.v{0n}}, Li.Two{Li.E.k{33n}, Li.E.v{0n}}], Li.E.k{66n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(Stay(_));
     stay.far(1n+Nat.double(q), Q.fits.bit(True{}, q, Nms.n31(), f), Li.le([q], [Li.Two{Li.E.k{33n}, Li.E.v{0n}}, Li.Two{Li.E.k{33n}, Li.E.v{0n}}], Li.E.k{66n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}))))

# a word from 56 to 63
def stay.last(+x: Nat, +h: Li.Le(56n, x), +g: Li.Le(1n+x, 64n)) -> My.Yes(Stay(Gr.U(x))):
  +fx = N.fits.le(Nms.n32(), x, 64n, K.le.trans(x, 1n+x, 64n, K.le.succ(x, x, K.le.refl(x)), g), {==})
  stay.of(x, below(40n, x, {==}, fx, K.le.trans(41n, 56n, x, {==}, h)), below(41n, x, {==}, fx, K.le.trans(42n, 56n, x, {==}, h)), below(54n, x, {==}, fx, K.le.trans(55n, 56n, x, {==}, h)), below(55n, x, {==}, fx, h), below(5n, x, {==}, fx, K.le.trans(6n, 56n, x, {==}, h)), above(64n, x, {==}, fx, g), above(65n, x, {==}, fx, K.le.trans(1n+x, 64n, 65n, g, {==})))

# a slot from 28 to 31
def stays.last(+q: Nat, +h: Li.Le(28n, q), +g: Li.Le(1n+q, 32n)) -> My.Yes(Stays(St.At(q))):
  K.and.i(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(Stay(_)); stay.last(Nat.double(q), Li.le([q], [Li.Two{Li.E.k{28n}, Li.E.v{0n}}, Li.Two{Li.E.k{28n}, Li.E.v{0n}}], Li.E.k{56n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}), Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{64n}, (g, (g, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(Stay(_)); stay.last(1n+Nat.double(q), Li.le([q], [Li.Two{Li.E.k{28n}, Li.E.v{0n}}, Li.Two{Li.E.k{28n}, Li.E.v{0n}}], Li.E.k{56n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}), Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{64n}, (g, (g, Unit{})), {==}))))

# a word from 6 to 39
def stay.low(+x: Nat, +l: Li.Le(6n, x), +g: Li.Le(1n+x, 40n)) -> My.Yes(Stay(Gr.U(x))):
  +fx = N.fits.le(Nms.n32(), x, 40n, K.le.trans(x, 1n+x, 40n, K.le.succ(x, x, K.le.refl(x)), g), {==})
  stay.of(x, above(40n, x, {==}, fx, g), above(41n, x, {==}, fx, K.le.trans(1n+x, 40n, 41n, g, {==})), above(54n, x, {==}, fx, K.le.trans(1n+x, 40n, 54n, g, {==})), above(55n, x, {==}, fx, K.le.trans(1n+x, 40n, 55n, g, {==})), below(5n, x, {==}, fx, l), above(64n, x, {==}, fx, K.le.trans(1n+x, 40n, 64n, g, {==})), above(65n, x, {==}, fx, K.le.trans(1n+x, 40n, 65n, g, {==})))

# a word from 42 to 53
def stay.mid(+x: Nat, +h: Li.Le(42n, x), +g: Li.Le(1n+x, 54n)) -> My.Yes(Stay(Gr.U(x))):
  +fx = N.fits.le(Nms.n32(), x, 54n, K.le.trans(x, 1n+x, 54n, K.le.succ(x, x, K.le.refl(x)), g), {==})
  stay.of(x, below(40n, x, {==}, fx, K.le.trans(41n, 42n, x, {==}, h)), below(41n, x, {==}, fx, h), above(54n, x, {==}, fx, g), above(55n, x, {==}, fx, K.le.trans(1n+x, 54n, 55n, g, {==})), below(5n, x, {==}, fx, K.le.trans(6n, 42n, x, {==}, h)), above(64n, x, {==}, fx, K.le.trans(1n+x, 54n, 64n, g, {==})), above(65n, x, {==}, fx, K.le.trans(1n+x, 54n, 65n, g, {==})))

# a slot from 8 to 19
def stays.low(+q: Nat, +l: Li.Le(8n, q), +g: Li.Le(1n+q, 20n)) -> My.Yes(Stays(St.At(q))):
  K.and.i(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(Stay(_)); stay.low(Nat.double(q), Li.le([q], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.d{Li.E.v{0n}}, (l, Unit{}), {==}), Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{20n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{20n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{40n}, (g, (g, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(Stay(_)); stay.low(1n+Nat.double(q), Li.le([q], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (l, Unit{}), {==}), Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{20n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{20n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{40n}, (g, (g, Unit{})), {==}))))

# a slot from 21 to 26
def stays.mid(+q: Nat, +h: Li.Le(21n, q), +g: Li.Le(1n+q, 27n)) -> My.Yes(Stays(St.At(q))):
  K.and.i(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(Stay(_)); stay.mid(Nat.double(q), Li.le([q], [Li.Two{Li.E.k{21n}, Li.E.v{0n}}, Li.Two{Li.E.k{21n}, Li.E.v{0n}}], Li.E.k{42n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==}), Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{27n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{27n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{54n}, (g, (g, Unit{})), {==}))),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(Stay(_)); stay.mid(1n+Nat.double(q), Li.le([q], [Li.Two{Li.E.k{21n}, Li.E.v{0n}}, Li.Two{Li.E.k{21n}, Li.E.v{0n}}], Li.E.k{42n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, (h, (h, Unit{})), {==}), Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{27n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{27n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{54n}, (g, (g, Unit{})), {==}))))

def past(c: Nat, k: Nat, h: Li.Le(c, k), g: {Nat.is_eq(c, k) == False{} : Bool}) -> Li.Le(1n+c, k):
  match c k:
    case 0n 0n:
      K.ft(Li.Le(1n, 0n), g)
    case 0n 1n+p:
      K.le.of_zero(p)
    case 1n+a 0n:
      K.ff(Li.Le(2n+a, 0n), h)
    case 1n+a 1n+b:
      past(a, b, h, g)

def stays.reg.if(q: Bool, +i: Nat, +e: {Nat.is_lt(i, 19n) == q : Bool}, +h: Li.Le(13n, i), +g: Li.Le(1n+i, 24n), +n: {Nat.is_eq(19n, i) == False{} : Bool}) -> My.Yes(Stays(St.At(Nat.add(8n, i)))):
  match q:
    case True{}:
      stays.mid(Nat.add(8n, i), Li.le([i], [Li.Two{Li.E.k{13n}, Li.E.v{0n}}], Li.E.k{21n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, (h, Unit{}), {==}), Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{19n}}], Li.E.a{Li.E.k{9n}, Li.E.v{0n}}, Li.E.k{27n}, (K.lt.le(i, 19n, e), Unit{}), {==}))
    case False{}:
      stays.last(Nat.add(8n, i), Li.le([i], [Li.Two{Li.E.k{20n}, Li.E.v{0n}}], Li.E.k{28n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, (past(19n, i, K.lt.not(i, 19n, e), n), Unit{}), {==}),
        Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{9n}, Li.E.v{0n}}, Li.E.k{32n}, (g, Unit{}), {==}))

def neither(a: Bool, b: Bool, h: My.Yes(Bool.not(Bool.or(a, b)))) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a b h:
    case True{} _ h0:
      K.ff(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h0)
    case False{} True{} h0:
      K.ff(K.P2({False{} == False{} : Bool}, {True{} == False{} : Bool}), h0)
    case False{} False{} _:
      ({==}, {==})

# a register that a function may write
def stays.reg(+i: Nat, +h: {Va.Reg.is_set(i) == True{} : Bool}) -> My.Yes(Stays(St.At(Nat.add(8n, i)))):
  +ab = neither(Nat.is_eq(12n, i), Nat.is_eq(19n, i), K.and.r(Va.Reg.is_valid(i), Bool.not(Bool.or(Nat.is_eq(12n, i), Nat.is_eq(19n, i))), h))
  +a = K.p2.fst({Nat.is_eq(12n, i) == False{} : Bool}, {Nat.is_eq(19n, i) == False{} : Bool}, ab)
  +b = K.p2.snd({Nat.is_eq(12n, i) == False{} : Bool}, {Nat.is_eq(19n, i) == False{} : Bool}, ab)
  Va.sides(My.Yes(Stays(St.At(Nat.add(8n, i)))), i, Va.set.valid(i, h), +l => stays.low(Nat.add(8n, i), K.le.add(8n, i), Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{9n}, Li.E.v{0n}}, Li.E.k{20n}, (l, Unit{}), {==})),
    +m => +g => stays.reg.if(Nat.is_lt(i, 19n), i, {==}, past(12n, i, m, a), g, b))

def not.or(a: Bool, +b: Bool, h: My.Yes(Bool.not(a || b))) -> My.Yes(Bool.not(b)):
  match a:
    case True{}:
      K.ff(My.Yes(Bool.not(b)), h)
    case False{}:
      h

def not.under(a: Bool, +b: Bool, +c: Bool, h: My.Yes(Bool.not(a || (b || c)))) -> My.Yes(Bool.not(a || c)):
  match a:
    case True{}:
      K.ff(My.Yes(False{}), h)
    case False{}:
      not.or(b, c, h)

def wider(+i: U32, +r: My.Yes(My.Reads(i))) -> My.Yes(Wide(i)):
  K.and.i(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), K.and.l(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)) && (Bool.not(U32.is_eq(34, i)) && Bool.not(U32.is_eq(38, i))), r), K.and.l(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.not(U32.is_eq(34, i)) && Bool.not(U32.is_eq(38, i)), K.and.r(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)) && (Bool.not(U32.is_eq(34, i)) && Bool.not(U32.is_eq(38, i))), r)))

def wider.two(+i: U32, +r: My.Yes(Free(i))) -> My.Yes(Wides(i)):
  K.and.i(Wide(i), Wide(U32.add(i, 1)), wider(i, K.and.l(My.Reads(i), My.Reads(U32.add(i, 1)), r)), wider(U32.add(i, 1), K.and.r(My.Reads(i), My.Reads(U32.add(i, 1)), r)))

# a turn that may read a word without the rule for the pages, or for the arrays, may read it with that rule
def pages.two(+two: U32, +i: U32, +r: My.Yes(My.Loads.in(two, i))) -> My.Yes(Pg.Loads.in(two, i)):
  K.and.i(Pg.Reads.in(two, i), Pg.Reads.in(two, U32.add(i, 1)), Ls.under(My.Reads(i), Pg.Reads(i), My.Under(two, i), +g => My.pages.reads(i, g), K.and.l(My.Reads.in(two, i), My.Reads.in(two, U32.add(i, 1)), r)),
    Ls.under(My.Reads(U32.add(i, 1)), Pg.Reads(U32.add(i, 1)), My.Under(two, U32.add(i, 1)), +g => My.pages.reads(U32.add(i, 1), g), K.and.r(My.Reads.in(two, i), My.Reads.in(two, U32.add(i, 1)), r)))

def arrays.two(+two: U32, +i: U32, +r: My.Yes(My.Loads.in(two, i))) -> My.Yes(Ar.Loads.in(two, i)):
  K.and.i(Ar.Reads.in(two, i), Ar.Reads.in(two, U32.add(i, 1)), Ls.under(My.Reads(i), Ar.Reads(i), My.Under(two, i), +g => My.arrays.reads(i, g), K.and.l(My.Reads.in(two, i), My.Reads.in(two, U32.add(i, 1)), r)),
    Ls.under(My.Reads(U32.add(i, 1)), Ar.Reads(U32.add(i, 1)), My.Under(two, U32.add(i, 1)), +g => My.arrays.reads(U32.add(i, 1), g), K.and.r(My.Reads.in(two, i), My.Reads.in(two, U32.add(i, 1)), r)))

# what may be read may be written, before the end
def write.answer(+two: U32, +i: U32, +r: My.Yes(Wide(i)), +t: My.Yes(Stay(i)), +l: My.Yes(U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)))) -> My.Yes(Am.Writes(two, i)):
  K.and.i(Bool.not(My.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)),
    Ls.with.two([1, 46, 47, 48, 49], i, not.under(U32.is_eq(1, i), U32.is_eq(3, i), My.Among([46, 47, 48, 49], i), K.and.l(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), r)),
      Ls.own.of(i, not.or(U32.is_eq(5, i), My.Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i), not.or(U32.is_eq(4, i), My.Among([5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i),
        K.and.r(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), r))), t)), l)

# not the word 34 too
def not.mid(a: Bool, b: Bool, +c: Bool, h: My.Yes(Bool.not(a || c)), g: My.Yes(Bool.not(b))) -> My.Yes(Bool.not(a || (b || c))):
  match a b h g:
    case True{} _ h0 _:
      h0
    case False{} True{} _ g0:
      K.ff(My.Yes(Bool.not(True{} || c)), g0)
    case False{} False{} h0 _:
      h0

def reads.pages(+i: U32, +r: My.Yes(My.Reads(i))) -> My.Yes(Bool.not(U32.is_eq(34, i))):
  K.and.l(Bool.not(U32.is_eq(34, i)), Bool.not(U32.is_eq(38, i)), K.and.r(Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)), Bool.not(U32.is_eq(34, i)) && Bool.not(U32.is_eq(38, i)),
    K.and.r(Bool.not(My.Among([1, 3, 46, 47, 48, 49], i)), Bool.not(My.Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)) && (Bool.not(U32.is_eq(34, i)) && Bool.not(U32.is_eq(38, i))), r)))

def write(+two: U32, +i: U32, +r: My.Yes(My.Reads(i)), +t: My.Yes(Stay(i)), +l: My.Yes(U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)))) -> My.Yes(My.Writes(two, i)):
  K.and.i(Bool.not(My.Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)),
    not.mid(U32.is_eq(1, i), U32.is_eq(34, i), My.Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i), K.and.l(Bool.not(My.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)), write.answer(two, i, wider(i, r), t, l)), reads.pages(i, r)), l)

# what each turn may write, a turn that reads an answer may write
def puts.answer(+two: U32, +i: U32, +h: My.Yes(My.Puts(two, i))) -> My.Yes(Am.Puts(two, i)):
  K.and.i(Am.Writes(two, i), Am.Writes(two, U32.add(i, 1)), Ls.writes(i, U32.is_lt(i, 128) || U32.is_lt(i, My.End(two)), K.and.l(My.Writes(two, i), My.Writes(two, U32.add(i, 1)), h)),
    Ls.writes(U32.add(i, 1), U32.is_lt(U32.add(i, 1), 128) || U32.is_lt(U32.add(i, 1), My.End(two)), K.and.r(My.Writes(two, i), My.Writes(two, U32.add(i, 1)), h)))

# the words of a slot before the frames are before the end
def low.one(+two: U32, +q: Nat, +g: Li.Le(1n+q, 64n)) -> My.Yes(My.Under(two, St.At(q))):
  +fq = N.fits.le(Nms.n31(), q, 64n, K.le.trans(q, 1n+q, 64n, K.le.succ(q, q, K.le.refl(q)), g), {==})
  My.or.l(U32.is_lt(St.At(q), 128), U32.is_lt(St.At(q), My.End(two)),
    (%Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(U32.is_lt(_, 128));
     Nu.lt.yes(Nat.double(q), 128n, Q.fits.double(q, Nms.n31(), fq), {==}, Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (g, (g, Unit{})), {==}))))

def low.two(+two: U32, +q: Nat, +g: Li.Le(1n+q, 64n)) -> My.Yes(My.Under(two, U32.add(St.At(q), 1))):
  +fq = N.fits.le(Nms.n31(), q, 64n, K.le.trans(q, 1n+q, 64n, K.le.succ(q, q, K.le.refl(q)), g), {==})
  My.or.l(U32.is_lt(U32.add(St.At(q), 1), 128), U32.is_lt(U32.add(St.At(q), 1), My.End(two)),
    (%Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(U32.is_lt(_, 128));
     Nu.lt.yes(1n+Nat.double(q), 128n, Q.fits.bit(True{}, q, Nms.n31(), fq), {==}, Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (g, (g, Unit{})), {==}))))

def loads.in(+two: U32, +i: U32, +r: My.Yes(Free(i)), +a: My.Yes(My.Under(two, i)), +b: My.Yes(My.Under(two, U32.add(i, 1)))) -> My.Yes(My.Loads.in(two, i)):
  K.and.i(My.Reads.in(two, i), My.Reads.in(two, U32.add(i, 1)), K.and.i(My.Reads(i), My.Under(two, i), K.and.l(My.Reads(i), My.Reads(U32.add(i, 1)), r), a), K.and.i(My.Reads(U32.add(i, 1)), My.Under(two, U32.add(i, 1)), K.and.r(My.Reads(i), My.Reads(U32.add(i, 1)), r), b))

def loads.low(+two: U32, +q: Nat, +r: My.Yes(Free(St.At(q))), +g: Li.Le(1n+q, 64n)) -> My.Yes(My.Loads.in(two, St.At(q))):
  loads.in(two, St.At(q), r, low.one(two, q, g), low.two(two, q, g))

# a slot before the frames
def puts.low(+two: U32, +q: Nat, +r: My.Yes(Free(St.At(q))), +t: My.Yes(Stays(St.At(q))), +g: Li.Le(1n+q, 64n)) -> My.Yes(My.Puts(two, St.At(q))):
  K.and.i(My.Writes(two, St.At(q)), My.Writes(two, U32.add(St.At(q), 1)),
    write(two, St.At(q), K.and.l(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)), r), K.and.l(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)), t), low.one(two, q, g)),
    write(two, U32.add(St.At(q), 1), K.and.r(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)), r), K.and.r(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)), t), low.two(two, q, g)))

def answer.low(+two: U32, +q: Nat, +r: My.Yes(Wides(St.At(q))), +t: My.Yes(Stays(St.At(q))), +g: Li.Le(1n+q, 64n)) -> My.Yes(Am.Puts(two, St.At(q))):
  K.and.i(Am.Writes(two, St.At(q)), Am.Writes(two, U32.add(St.At(q), 1)),
    write.answer(two, St.At(q), K.and.l(Wide(St.At(q)), Wide(U32.add(St.At(q), 1)), r), K.and.l(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)), t), low.one(two, q, g)),
    write.answer(two, U32.add(St.At(q), 1), K.and.r(Wide(St.At(q)), Wide(U32.add(St.At(q), 1)), r), K.and.r(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)), t), low.two(two, q, g)))

# the end of the frames in words
def end(+top: Nat, +f: Fits(Nat.double(top))) -> {My.End(U32.from_nat(Nat.double(top))) == Gr.U(Nat.double(Fr.Frame.end(top))) : U32}:
  %Equal.sym(U32, U32.mul(U32.from_nat(Nat.double(top)), 32), Gr.U(Nat.mul(Nat.double(top), 32n)), Wr.u32.mul.nat(Nat.double(top), 32n, f)) : {U32.add(128, _) == Gr.U(Nat.double(Fr.Frame.end(top))) : U32}
  %Equal.sym(Nat, Nat.mul(Nat.double(top), 32n), Nat.double(Nat.mul(Nms.n16(), Nat.double(top))), Equal.trans(Nat, Nat.mul(Nat.double(top), 32n), Nat.mul(32n, Nat.double(top)), Nat.double(Nat.mul(Nms.n16(), Nat.double(top))),
    Li.mul.flip(Nat.double(top), 32n), Su.mul.even(Nms.n16(), Nat.double(top)))) : {U32.add(128, Gr.U(_)) == Gr.U(Nat.double(Fr.Frame.end(top))) : U32}
  Equal.sym(U32, Gr.U(Nat.add(128n, Nat.double(Nat.mul(Nms.n16(), Nat.double(top))))), U32.add(128, Gr.U(Nat.double(Nat.mul(Nms.n16(), Nat.double(top))))), Gr.nat(128n, Nat.double(Nat.mul(Nms.n16(), Nat.double(top)))))

# and those of a slot of the frames
def far.one(+m: Mm.Buffers, +top: Nat, +two: U32, +q: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +g: Li.Le(1n+q, Fr.Frame.end(top))) -> My.Yes(My.Under(two, St.At(q))):
  (+sp, +rt) = hr
  (+z, h1) = sp
  (_, h2) = h1
  (+fz, +lz) = h2
  +e = Fr.Frame.end(top)
  +f31 = Fr.room.fits(m, top, q, hr, g)
  +f30e = N.fits.le(Nms.n30(), Nat.double(e), z, lz, fz)
  +f32e = Nu.small(Nms.n30(), Nat.double(e), {==}, f30e)
  +ftop = N.fits.le(Nms.n32(), Nat.double(top), Nat.double(e), Li.le([Nat.double(top), Nat.mul(15n, Nat.double(top))], [], Li.E.v{0n}, Li.E.d{Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Unit{}, {==}), f32e)
  +et : {My.End(two) == Gr.U(Nat.double(e)) : U32} = (%K.some.inj(U32, U32.from_nat(Nat.double(top)), two, Equal.trans(Maybe<&2, U32>, Some{U32.from_nat(Nat.double(top))}, Me.Read(m, 3, 4), Some{two}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, 4), Some{U32.from_nat(Nat.double(top))}, rt), r4)) :
    {My.End(_) == Gr.U(Nat.double(e)) : U32}; end(top, ftop))
  My.or.r(U32.is_lt(St.At(q), 128), U32.is_lt(St.At(q), My.End(two)),
      (%Equal.sym(U32, My.End(two), Gr.U(Nat.double(e)), et) : My.Yes(U32.is_lt(St.At(q), _)); %Equal.sym(U32, St.At(q), Gr.U(Nat.double(q)), St.at.u(q)) : My.Yes(U32.is_lt(_, Gr.U(Nat.double(e))));
       Nu.lt.yes(Nat.double(q), Nat.double(e), Q.fits.double(q, Nms.n31(), f31), f32e, Li.le([q, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (g, (g, Unit{})), {==}))))

def far.two(+m: Mm.Buffers, +top: Nat, +two: U32, +q: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +g: Li.Le(1n+q, Fr.Frame.end(top))) -> My.Yes(My.Under(two, U32.add(St.At(q), 1))):
  (+sp, +rt) = hr
  (+z, h1) = sp
  (_, h2) = h1
  (+fz, +lz) = h2
  +e = Fr.Frame.end(top)
  +f31 = Fr.room.fits(m, top, q, hr, g)
  +f30e = N.fits.le(Nms.n30(), Nat.double(e), z, lz, fz)
  +f32e = Nu.small(Nms.n30(), Nat.double(e), {==}, f30e)
  +ftop = N.fits.le(Nms.n32(), Nat.double(top), Nat.double(e), Li.le([Nat.double(top), Nat.mul(15n, Nat.double(top))], [], Li.E.v{0n}, Li.E.d{Li.E.a{Li.E.k{Nms.n64()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Unit{}, {==}), f32e)
  +et : {My.End(two) == Gr.U(Nat.double(e)) : U32} = (%K.some.inj(U32, U32.from_nat(Nat.double(top)), two, Equal.trans(Maybe<&2, U32>, Some{U32.from_nat(Nat.double(top))}, Me.Read(m, 3, 4), Some{two}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 3, 4), Some{U32.from_nat(Nat.double(top))}, rt), r4)) :
    {My.End(_) == Gr.U(Nat.double(e)) : U32}; end(top, ftop))
  My.or.r(U32.is_lt(U32.add(St.At(q), 1), 128), U32.is_lt(U32.add(St.At(q), 1), My.End(two)),
      (%Equal.sym(U32, My.End(two), Gr.U(Nat.double(e)), et) : My.Yes(U32.is_lt(U32.add(St.At(q), 1), _)); %Equal.sym(U32, U32.add(St.At(q), 1), Gr.U(1n+Nat.double(q)), St.at.next.u(q)) : My.Yes(U32.is_lt(_, Gr.U(Nat.double(e))));
       Nu.lt.yes(1n+Nat.double(q), Nat.double(e), Q.fits.bit(True{}, q, Nms.n31(), f31), f32e, Li.le([q, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (g, (g, Unit{})), {==}))))

def loads.far(+m: Mm.Buffers, +top: Nat, +two: U32, +q: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +h: Li.Le(27n, q), +g: Li.Le(1n+q, Fr.Frame.end(top))) -> My.Yes(My.Loads.in(two, St.At(q))):
  loads.in(two, St.At(q), loads(q, Fr.room.fits(m, top, q, hr, g), h), far.one(m, top, two, q, r4, hr, g), far.two(m, top, two, q, r4, hr, g))

# a slot from 33 on, before the end of the frames
def puts(+m: Mm.Buffers, +top: Nat, +two: U32, +q: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +h: Li.Le(33n, q), +g: Li.Le(1n+q, Fr.Frame.end(top))) -> My.Yes(My.Puts(two, St.At(q))):
  +fq = Fr.room.fits(m, top, q, hr, g)
  +r = loads(q, fq, K.le.trans(27n, 33n, q, {==}, h))
  +t = stays.far(q, fq, h)
  K.and.i(My.Writes(two, St.At(q)), My.Writes(two, U32.add(St.At(q), 1)),
    write(two, St.At(q), K.and.l(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)), r), K.and.l(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)), t), far.one(m, top, two, q, r4, hr, g)),
    write(two, U32.add(St.At(q), 1), K.and.r(My.Reads(St.At(q)), My.Reads(U32.add(St.At(q), 1)), r), K.and.r(Stay(St.At(q)), Stay(U32.add(St.At(q), 1)), t), far.two(m, top, two, q, r4, hr, g)))

# A frame of the program
# ----------------------

def local.in(+m: Mm.Buffers, +top: Nat, +two: U32, +sp: Nat, +bank: Bool, +j: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nms.n16()), +hj: Li.Le(1n+j, top)) -> My.Yes(My.Loads.in(two, St.At(Nat.add(Fr.Fp(sp, top, bank), j)))):
  +q = Nat.add(Fr.Fp(sp, top, bank), j)
  loads.far(m, top, two, q, r4, hr,
    Li.le([Fr.Fp(sp, top, bank), j], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{27n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}),
    Fr.local.lt.end(sp, top, bank, j, hsp, hj))

# the local j may be read
def local.loads(+m: Mm.Buffers, +top: Nat, +two: U32, +sp: Nat, +bank: Bool, +j: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nms.n16()), +hj: Li.Le(1n+j, top)) -> My.Yes(My.Loads.in(two, St.At(Nat.add(j, Fr.Fp(sp, top, bank))))):
  %K.add.comm(Fr.Fp(sp, top, bank), j) : My.Yes(My.Loads.in(two, St.At(_)))
  local.in(m, top, two, sp, bank, j, r4, hr, hsp, hj)

# and written
def local.puts(+m: Mm.Buffers, +top: Nat, +two: U32, +sp: Nat, +bank: Bool, +d: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nms.n16()), +hd: Li.Le(1n+d, top)) -> My.Yes(My.Puts(two, S.Place(U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(d)))):
  %St.at.place(Fr.Fp(sp, top, bank), d) : My.Yes(My.Puts(two, _))
  puts(m, top, two, Nat.add(Fr.Fp(sp, top, bank), d), r4, hr,
    Li.le([Fr.Fp(sp, top, bank), d], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{33n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}),
    Fr.local.lt.end(sp, top, bank, d, hsp, hd))

# the other frame of the same depth
def alt.puts(+m: Mm.Buffers, +top: Nat, +two: U32, +sp: Nat, bank: Bool, +d: Nat, +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nms.n16()), +hd: Li.Le(1n+d, top)) -> My.Yes(My.Puts(two, S.Place(U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(d)))):
  match bank:
    case False{}:
      local.puts(m, top, two, sp, True{}, d, r4, hr, hsp, hd)
    case True{}:
      local.puts(m, top, two, sp, False{}, d, r4, hr, hsp, hd)

def reg.loads.low(+k: Nat, +hk: Li.Le(1n+k, 8n)) -> My.Yes(Free(St.At(Nat.add(k, 8n)))):
  loads.first(Nat.add(k, 8n), Li.le([k], [], Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==}),
    Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, Li.E.k{17n}, (hk, Unit{}), {==}))

def reg.loads.next(+k: Nat, +hl: Li.Le(12n, k), +hk: Li.Le(1n+k, 15n)) -> My.Yes(Free(St.At(Nat.add(k, 8n)))):
  loads.second(Nat.add(k, 8n), Li.le([k], [Li.Two{Li.E.k{12n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, (hl, Unit{}), {==}),
    Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{15n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, Li.E.k{23n}, (hk, Unit{}), {==}))

# one from 17 to 23, which is not 18
def reg.high(q: Bool, +k: Nat, +e: {Nat.is_eq(17n, k) == q : Bool}, +l: Li.Le(17n, k), +g: Li.Le(1n+k, 24n), +n: {Nat.is_eq(18n, k) == False{} : Bool}) -> My.Yes(Free(St.At(Nat.add(k, 8n)))):
  match q:
    case True{}:
      %K.eq.nat(17n, k, e) : My.Yes(Free(St.At(Nat.add(_, 8n))))
      {==}
    case False{}:
      loads(Nat.add(k, 8n), N.fits.le(Nms.n31(), Nat.add(k, 8n), Nms.n32(), Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nms.n32()}, (g, Unit{}), {==}), {==}),
        Li.le([k], [Li.Two{Li.E.k{19n}, Li.E.v{0n}}], Li.E.k{27n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, (past(18n, k, past(17n, k, l, e), n), Unit{}), {==}))

# the register k that a code may read
def reg.free(+k: Nat, +hv: {Va.Reg.is_valid(k) == True{} : Bool}) -> My.Yes(Free(St.At(Nat.add(k, 8n)))):
  Va.sides(My.Yes(Free(St.At(Nat.add(k, 8n)))), k, hv, +l => reg.loads.low(k, l), +m => _ => Va.cases(My.Yes(Free(St.At(Nat.add(k, 8n)))), k, hv, +l => reg.loads.next(k, m, l), +l => +h => reg.high(Nat.is_eq(17n, k), k, {==}, l, h, Va.not.wide(k, hv))))

def reg.loads(+two: U32, +k: Nat, +hv: {Va.Reg.is_valid(k) == True{} : Bool}) -> My.Yes(My.Loads.in(two, St.At(Nat.add(k, 8n)))):
  loads.low(two, Nat.add(k, 8n), reg.free(k, hv), Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, Li.E.k{Nms.n64()}, (Va.small(k, hv), Unit{}), {==}))

# the call sp that has not returned
def saved.free(+sp: Nat, +hsp: Li.Le(1n+sp, Nms.n16())) -> My.Yes(Free(St.At(Nat.add(Nms.n32(), sp)))):
  loads(Nat.add(Nms.n32(), sp), N.fits.le(Nms.n31(), Nat.add(Nms.n32(), sp), Nms.n64(), Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}, Li.E.k{Nms.n64()}, (hsp, Unit{}), {==}), {==}),
    Li.le([sp], [], Li.E.k{27n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}, Unit{}, {==}))

def saved.loads(+two: U32, +sp: Nat, +hsp: Li.Le(1n+sp, Nms.n16())) -> My.Yes(My.Loads.in(two, St.At(Nat.add(Nms.n32(), sp)))):
  loads.low(two, Nat.add(Nms.n32(), sp), saved.free(sp, hsp), Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}}, Li.E.k{Nms.n64()}, (hsp, Unit{}), {==}))

# a call of a function is at the depth 1 at least. At the depth 0 Turn.out calls, and that turn has the rule of the start of the program (may_start.bend)
def saved.stays(+sp: Nat, +h1: Li.Le(1n, sp), +hsp: Li.Le(1n+sp, Nms.n16())) -> My.Yes(Stays(St.At(Nat.add(Nms.n32(), sp)))):
  stays.far(Nat.add(Nms.n32(), sp), N.fits.le(Nms.n31(), Nat.add(Nms.n32(), sp), Nms.n64(), Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}, Li.E.k{Nms.n64()}, (hsp, Unit{}), {==}), {==}),
    Li.le([sp], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{33n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}, (h1, Unit{}), {==}))

def saved.puts(+two: U32, +sp: Nat, +h1: Li.Le(1n, sp), +hsp: Li.Le(1n+sp, Nms.n16())) -> My.Yes(My.Puts(two, St.At(Nat.add(Nms.n32(), sp)))):
  puts.low(two, Nat.add(Nms.n32(), sp), saved.free(sp, hsp), saved.stays(sp, h1, hsp), Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{Nms.n32()}, Li.E.v{0n}}}, Li.E.k{Nms.n64()}, (hsp, Unit{}), {==}))

# the slot after one: its words are the next two
def second(+b: Nat, +i: Nat) -> {U32.add(S.Place(U32.from_nat(b), U32.from_nat(i)), 2) == S.Place(U32.from_nat(b), U32.from_nat(1n+i)) : U32}:
  %St.at.place(b, i) : {U32.add(_, 2) == S.Place(U32.from_nat(b), U32.from_nat(1n+i)) : U32}
  %St.at.place(b, 1n+i) : {U32.add(St.At(Nat.add(b, i)), 2) == _ : U32}
  %Equal.sym(Nat, Nat.add(b, 1n+i), 1n+Nat.add(b, i), K.add.succ(b, i)) : {U32.add(St.At(Nat.add(b, i)), 2) == St.At(_) : U32}
  %Equal.sym(U32, St.At(Nat.add(b, i)), Gr.U(Nat.double(Nat.add(b, i))), St.at.u(Nat.add(b, i))) : {U32.add(_, 2) == St.At(1n+Nat.add(b, i)) : U32}
  %Equal.sym(U32, St.At(1n+Nat.add(b, i)), Gr.U(2n+Nat.double(Nat.add(b, i))), St.at.u(1n+Nat.add(b, i))) : {U32.add(Gr.U(Nat.double(Nat.add(b, i))), 2) == _ : U32}
  %K.add.comm(Nat.double(Nat.add(b, i)), 2n) : {U32.add(Gr.U(Nat.double(Nat.add(b, i))), 2) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(Nat.add(b, i)), 2n)), U32.add(Gr.U(Nat.double(Nat.add(b, i))), 2), Gr.nat(Nat.double(Nat.add(b, i)), 2n))

# From the invariant of the machine
# ---------------------------------

def inv.puts(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +d: Nat, +h: Sp.Inv(n, top, two, s, vs, cs, bank, m), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hd: Li.Le(1n+d, top)) ->
  My.Yes(My.Puts(two, S.Place(U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(d)))):
  local.puts(m, top, two, Fr.Depth(cs), bank, d, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, h), Sp.inv.room(n, top, two, s, vs, cs, bank, m, h), hsp, hd)

def inv.loads(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +j: Nat, +h: Sp.Inv(n, top, two, s, vs, cs, bank, m), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hj: Li.Le(1n+j, top)) ->
  My.Yes(My.Loads.in(two, St.At(Nat.add(j, Fr.Fp(Fr.Depth(cs), top, bank))))):
  local.loads(m, top, two, Fr.Depth(cs), bank, j, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, h), Sp.inv.room(n, top, two, s, vs, cs, bank, m, h), hsp, hj)

def reg.puts(+two: U32, +i: Nat, +hs: {Va.Reg.is_set(i) == True{} : Bool}) -> My.Yes(My.Puts(two, St.At(Nat.add(8n, i)))):
  +hv = Va.set.valid(i, hs)
  puts.low(two, Nat.add(8n, i), (%K.add.comm(i, 8n) : My.Yes(Free(St.At(_))); reg.free(i, hv)), stays.reg(i, hs),
    Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, Li.E.k{Nms.n64()}, (Va.small(i, hv), Unit{}), {==}))

# a turn of the start reads what most turns read
def arg.start(o: O.Mode, +two: U32, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32, x: O.Arg(o, two, a, e, pc, fp, m, l, h)) -> Be.operand_Arg(o, two, a, e, pc, fp, m, l, h):
  match o:
    case O.Mode.local{}:
      x
    case O.Mode.const{}:
      x
    case O.Mode.cell{_}:
      x
    case O.Mode.reg{}:
      x

def ins.start(+two: U32, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, h: S.Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Be.step_Ins(two, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (f, (g, (x, y)))))))) = h
  (c, (a, (b, (p, (q, (f, (g, (arg.start(p, two, a, e, pc, fp, m, xl, xh, x), arg.start(q, two, b, e, pc, fp, m, yl, yh, y)))))))))

# a word that most turns may write, a turn of the start may write
def start.word(+two: U32, +i: U32, h: My.Yes(My.Writes(two, i))) -> My.Yes(Mst.Writes(two, i)):
  Ls.under(Bool.not(Ls.Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), Bool.not(Ls.Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i)), Ls.Under(two, i), +g => Mw.shorter([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], [52, 53, 40, 41, 54, 55, 5, 64, 65], i, g), h)

def start.puts(+two: U32, +i: U32, +h: My.Yes(My.Puts(two, i))) -> My.Yes(Mst.Puts(two, i)):
  K.and.i(Mst.Writes(two, i), Mst.Writes(two, U32.add(i, 1)), start.word(two, i, K.and.l(My.Writes(two, i), My.Writes(two, U32.add(i, 1)), h)), start.word(two, U32.add(i, 1), K.and.r(My.Writes(two, i), My.Writes(two, U32.add(i, 1)), h)))
