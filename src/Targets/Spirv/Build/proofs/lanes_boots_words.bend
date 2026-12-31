# The words that the first lane writes at the start of a dispatch
# ===============================================================
#
# ./lanes_boots_decide.bend says of a word that is in no list that it stays. Here a word is a number of control, or of the memory, and is in no list when it is none of a few numbers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/boots_hears.bend as Bh
import ./lanes_links.bend as Ln
import ./lanes_idle_apart.bend as Ap

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# control has fewer than 2^32 words up to j, and to the end of the slice
def Fits(+j: Nat) -> Data:
  Yes(Nu.fits(Nm.n32(), j))

# j is not the word q of the area r of the first slice
def Not(+two: Nat, +j: Nat, +r: Nat, +q: U32) -> Data:
  {Nat.is_eq(j, Ap.Off(two, r, q)) == False{} : Bool}

def Nots(ps: V.Cells(), +two: Nat, +j: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{V.Cell{+r, +q, _}, rest}:
      K.P2(Not(two, j, r, q), Nots(rest, two, j))

def one(+two: Nat, +r: Nat, +q: U32, +j: Nat, +fs: Fits(Sl.Slice.size(two)), +fj: Fits(j), +n: Not(two, j, r, q), +hr: Yes(Nat.is_lt(r, 2n)), +hq: Yes(U32.is_lt(q, 128))) -> Yes(W.Apart(Ar.Buf(Ln.Areas(Ln.Halves(two)), r), Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q), 0, Gr.U(j))):
  +x = Ap.Off(two, r, q)
  +hi = Ap.off.in(two, r, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, hq)))
  +fx = Nu.fits.le(Nm.n32(), x, Sl.Slice.size(two), K.le.trans(x, 1n+x, Sl.Slice.size(two), K.le.succ(x, x, K.le.refl(x)), hi), fs)
  %Equal.sym(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, r, q), Gr.U(x), Ap.at(two, 0n, r, q, hr)) : {W.Apart(Ar.Buf(Ln.Areas(Ln.Halves(two)), r), _, 0, Gr.U(j)) == True{} : Bool}
  %Equal.sym(U32, Ar.Buf(Ln.Areas(Ln.Halves(two)), r), 0, Ap.buf(two, r, hr)) : {W.Apart(_, Gr.U(x), 0, Gr.U(j)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(x)), False{}, Pp.other.word(j, x, fj, fx, n)) : {Bool.not(U32.is_eq(0, 0)) || Bool.not(_) == True{} : Bool}
  {==}

# the cells are words of control or of the slice, below 128. As Ap.Ins, for a lane that has work: it may write each of them
def In(ps: V.Cells()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      (Nat.is_lt(r, 2n) && U32.is_lt(q, 128)) && In(rest)

# LEMMA: a word of control
def misses(ps: V.Cells(), +two: Nat, +j: Nat, +fs: Fits(Sl.Slice.size(two)), +fj: Fits(j), +h: L.Yes(In(ps)), n: Nots(ps, two, j)) -> R.Miss(ps, Ln.Areas(Ln.Halves(two)), 0, 0, Gr.U(j)):
  match ps n:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{+a, more}:
      +i = K.and.l(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), In(rest), h)
      (one(two, r, q, j, fs, fj, a, K.and.l(Nat.is_lt(r, 2n), U32.is_lt(q, 128), i), K.and.r(Nat.is_lt(r, 2n), U32.is_lt(q, 128), i)), misses(rest, two, j, fs, fj, K.and.r(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), In(rest), h), more))

# What the host's answer changes
# ------------------------------

# none of the five words of ../../Machine/proofs/boots_hears.bend
def Quiet(+two: Nat, +j: Nat) -> Data:
  Nots(Bh.Words(0, 0, 0, 0, 0), two, j)

def hears(+two: Nat, +j: Nat, +r4: U32, +al: U32, +tw: U32, +ak: U32, +sh: U32, +fs: Fits(Sl.Slice.size(two)), +fj: Fits(j), +n: Quiet(two, j)) -> R.Miss(Bh.Words(r4, al, tw, ak, sh), Y.Areas(two), 0, 0, Gr.U(j)):
  misses(Bh.Words(r4, al, tw, ak, sh), two, j, fs, fj, {==}, n)

def far(+b: U32, +i: U32, +j: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}) -> {W.Apart(0, i, b, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, 0), False{}, o) : {Bool.not(_) || Bool.not(U32.is_eq(j, i)) == True{} : Bool}
  {==}

# no word of another buffer
def hears.far(+two: Nat, +b: U32, +j: U32, +r4: U32, +al: U32, +tw: U32, +ak: U32, +sh: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}) -> R.Miss(Bh.Words(r4, al, tw, ak, sh), Y.Areas(two), 0, b, j):
  (far(b, 4, j, o), (far(b, 34, j, o), (far(b, 38, j, o), (far(b, Ar.Addr(Y.Areas(two), 0, 1n, G.At.asks()), j, o), (far(b, Ar.Addr(Y.Areas(two), 0, 1n, G.At.short()), j, o), Unit{})))))

# What Top changes
# ----------------

def Tops(+two: Nat) -> Ar.Areas():
  To.Areas(Y.Halves(two), 64n)

def tops.of(+two: Nat, h: Ar.Areas.fine(Ln.Areas(Ln.Halves(two)))) -> Ar.Areas.fine(Tops(two)):
  match h:
    case Tuple{+a, Tuple{Tuple{+b, _}, Tuple{+c, _}}}:
      (a, ((b, ({==}, Unit{})), (c, (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{}))))))

# the areas are apart: the machine and the links of the first slice, and the watched frames in the memory
def tops.fine(+two: Nat, +sm: Sw.Small(two)) -> Ar.Areas.fine(Tops(two)):
  tops.of(two, Ln.fine(two, sm))

# a word of control but the one with the place of the frames, which only is read
def tops(+two: Nat, +j: Nat, +o: U32, +fs: Fits(Sl.Slice.size(two)), +fj: Fits(j), +n: {Nat.is_eq(j, 54n) == False{} : Bool}) -> R.Miss(To.Words(0n, 0, o, Ar.Num{0}, Ar.Num{0}), Tops(two), 0, 0, Gr.U(j)):
  (one(two, 0n, G.Reg.base(), j, fs, fj, n, {==}, {==}), ({==}, ({==}, Unit{})))

# a word of the memory but the two
def tops.memory(+two: Nat, +j: U32, +o: U32, +n1: {U32.is_eq(j, 128) == False{} : Bool}, +n2: {U32.is_eq(j, 2046) == False{} : Bool}) -> R.Miss(To.Words(0n, 0, o, Ar.Num{0}, Ar.Num{0}), Tops(two), 0, 1, j):
  ({==}, ((%Equal.sym(Bool, U32.is_eq(j, 128), False{}, n1) : {Bool.not(U32.is_eq(1, 1)) || Bool.not(_) == True{} : Bool}; {==}), ((%Equal.sym(Bool, U32.is_eq(j, 2046), False{}, n2) : {Bool.not(U32.is_eq(1, 1)) || Bool.not(_) == True{} : Bool}; {==}), Unit{})))

def other(+b: U32, +i: U32, +j: U32, +o: {U32.is_eq(b, 1) == False{} : Bool}) -> {W.Apart(1, i, b, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, 1), False{}, o) : {Bool.not(_) || Bool.not(U32.is_eq(j, i)) == True{} : Bool}
  {==}

# and each word of the arrays and of the program
def tops.far(+two: Nat, +b: U32, +j: U32, +o: U32, +n0: {U32.is_eq(b, 0) == False{} : Bool}, +n1: {U32.is_eq(b, 1) == False{} : Bool}) -> R.Miss(To.Words(0n, 0, o, Ar.Num{0}, Ar.Num{0}), Tops(two), 0, b, j):
  (far(b, 54, j, n0), (other(b, 128, j, n1), (other(b, 2046, j, n1), Unit{})))
