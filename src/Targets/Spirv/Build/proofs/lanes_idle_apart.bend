# A word outside of a slice is none of its words
# ==============================================
#
# The laws of words (../../Machine/proofs/areas_run.bend) keep each word that is none of a list. All words of such a list are in one slice, so each word before or behind this slice stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_boots_act.bend as Act

# before the slice of the lane l, or behind it
def Out(+l: Nat, +two: Nat, +j: Nat) -> Data:
  Either<&2, &2, Li.Le(1n+j, Nat.mul(l, Sl.Slice.size(two))), Li.Le(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), j)>

def less.ne(b: Bool, +x: Nat, +y: Nat, +e: {Nat.is_eq(x, y) == b : Bool}, h: Li.Le(1n+x, y)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(1n+x, x), True{}, Ar.over(x), (%Equal.sym(Nat, x, y, K.eq.nat(x, y, e)) : Li.Le(1n+x, _); h)))
    case False{}:
      {==}

def more.ne(b: Bool, +x: Nat, +y: Nat, +e: {Nat.is_eq(x, y) == b : Bool}, h: Li.Le(1n+y, x)) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_le(1n+y, y), True{}, Ar.over(y), (%K.eq.nat(x, y, e) : Li.Le(1n+y, _); h)))
    case False{}:
      {==}

def no.two(-T: Type, p: Nat, h: {Nat.is_lt(2n+p, 2n) == True{} : Bool}) -> T:
  match p:
    case 0n:
      K.ff(T, h)
    case 1n+(+q):
      K.ff(T, h)

# where the word q of the area r is, from the start of the slice on
def Off(+two: Nat, r: Nat, +q: U32) -> Nat:
  match r:
    case 0n:
      U32.to_nat(q)
    case 1n+_:
      Nat.add(Sl.Slice.links(two), U32.to_nat(q))

def off.in(+two: Nat, r: Nat, +q: U32, +h: Li.Le(1n+U32.to_nat(q), 128n)) -> Li.Le(1n+Off(two, r, q), Sl.Slice.size(two)):
  match r:
    case 0n:
      Li.lin([U32.to_nat(q), two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, {==}, (h, {==}))
    case 1n+_:
      Li.lin([U32.to_nat(q), two], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, {==}, (h, {==}))

# the address as a number
def at(+two: Nat, +l: Nat, r: Nat, +q: U32, h: {Nat.is_lt(r, 2n) == True{} : Bool}) -> {Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), r, q) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Off(two, r, q))) : U32}:
  match r:
    case 0n:
      +a = Nat.mul(l, Sl.Slice.size(two))
      %Ar.as.nat(q) : {U32.add(Gr.U(a), U32.add(0, _)) == Gr.U(Nat.add(a, U32.to_nat(q))) : U32}
      %Equal.sym(U32, U32.add(0, Gr.U(U32.to_nat(q))), Gr.U(U32.to_nat(q)), Gr.zero.l(Gr.U(U32.to_nat(q)))) : {U32.add(Gr.U(a), _) == Gr.U(Nat.add(a, U32.to_nat(q))) : U32}
      Equal.sym(U32, Gr.U(Nat.add(a, U32.to_nat(q))), U32.add(Gr.U(a), Gr.U(U32.to_nat(q))), Gr.nat(a, U32.to_nat(q)))
    case 1n:
      %Ar.as.nat(q) : {Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), 1n, _) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), U32.to_nat(q)))) : U32}
      Ln.place(two, l, Ln.Halves(two), U32.to_nat(q), Ln.halves(two))
    case 2n+(+p):
      no.two({Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), 2n+p, q) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Off(two, 2n+p, q))) : U32}, p, h)

def ne(+l: Nat, +two: Nat, +j: Nat, +o: Nat, +ho: Li.Le(1n+o, Sl.Slice.size(two)), h: Out(l, two, j)) -> {Nat.is_eq(j, Nat.add(Nat.mul(l, Sl.Slice.size(two)), o)) == False{} : Bool}:
  match h:
    case Inl{+a}:
      +m = Nat.mul(l, Sl.Slice.size(two))
      less.ne(Nat.is_eq(j, Nat.add(m, o)), j, Nat.add(m, o), {==}, K.le.trans(1n+j, m, Nat.add(m, o), a, K.le.add(m, o)))
    case Inr{+a}:
      +m = Nat.mul(l, Sl.Slice.size(two))
      more.ne(Nat.is_eq(j, Nat.add(m, o)), j, Nat.add(m, o), {==}, Li.lin([m, o, Sl.Slice.size(two), j], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (ho, (a, {==}))))

# all of them are words of the slice
def Ins(ps: V.Cells(), +rs: Ar.Areas()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      (Nat.is_lt(r, 2n) && U32.is_lt(q, 128)) && Ins(rest, rs)

def buf(+two: Nat, r: Nat, h: {Nat.is_lt(r, 2n) == True{} : Bool}) -> {Ar.Buf(Ln.Areas(Ln.Halves(two)), r) == 0 : U32}:
  match r:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      no.two({Ar.Buf(Ln.Areas(Ln.Halves(two)), 2n+p) == 0 : U32}, p, h)

def one(+l: Nat, +two: Nat, +r: Nat, +q: U32, +j: Nat, +fs: Sc.Yes(Nu.fits(Nm.n32(), Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)))), +fj: Sc.Yes(Nu.fits(Nm.n32(), j)), +o: Out(l, two, j), +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, +hq: {U32.is_lt(q, 128) == True{} : Bool}) ->
    {W.Apart(Ar.Buf(Ln.Areas(Ln.Halves(two)), r), Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), r, q), 0, Gr.U(j)) == True{} : Bool}:
  +m = Nat.mul(l, Sl.Slice.size(two))
  +x = Nat.add(m, Off(two, r, q))
  +hi = off.in(two, r, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, hq)))
  +fx = Nu.fits.le(Nm.n32(), x, Nat.add(m, Sl.Slice.size(two)), Li.lin([m, Off(two, r, q), Sl.Slice.size(two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (hi, {==})), fs)
  %Equal.sym(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), r, q), Gr.U(x), at(two, l, r, q, hr)) : {W.Apart(Ar.Buf(Ln.Areas(Ln.Halves(two)), r), _, 0, Gr.U(j)) == True{} : Bool}
  %Equal.sym(U32, Ar.Buf(Ln.Areas(Ln.Halves(two)), r), 0, buf(two, r, hr)) : {W.Apart(_, Gr.U(x), 0, Gr.U(j)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(x)), False{}, Pp.other.word(j, x, fj, fx, ne(l, two, j, Off(two, r, q), hi, o))) : {Bool.not(U32.is_eq(0, 0)) || Bool.not(_) == True{} : Bool}
  {==}

# LEMMA
def misses(ps: V.Cells(), +l: Nat, +two: Nat, +j: Nat, +fs: Sc.Yes(Nu.fits(Nm.n32(), Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)))), +fj: Sc.Yes(Nu.fits(Nm.n32(), j)), +o: Out(l, two, j), +h: L.Yes(Ins(ps, Ln.Areas(Ln.Halves(two))))) -> R.Miss(ps, Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), 0, Gr.U(j)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest}:
      +rs = Ln.Areas(Ln.Halves(two))
      +a = K.and.l(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), Ins(rest, rs), h)
      (one(l, two, r, q, j, fs, fj, o, K.and.l(Nat.is_lt(r, 2n), U32.is_lt(q, 128), a), K.and.r(Nat.is_lt(r, 2n), U32.is_lt(q, 128), a)), misses(rest, l, two, j, fs, fj, o, K.and.r(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), Ins(rest, rs), h)))

# The slices of two lanes
# -----------------------

def times(a: Nat, b: Nat, +s: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.mul(a, s), Nat.mul(b, s)):
  Act.le.times(a, b, s, h)

def up(+p: Nat, +z: Nat, +i: Nat, +hi: Li.Le(1n+i, z)) -> Li.Le(1n+Nat.add(Nat.mul(p, z), i), Nat.mul(1n+p, z)):
  Li.lin([Nat.mul(p, z), i, z], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, {==}, (hi, {==}))

def above(p: Nat, l: Nat, e: {Nat.is_lt(p, l) == False{} : Bool}, n: {Nat.is_eq(p, l) == False{} : Bool}) -> Li.Le(1n+l, p):
  match p l:
    case 0n 0n:
      K.ff(Li.Le(1n, 0n), Equal.sym(Bool, True{}, False{}, n))
    case 0n 1n+(+l):
      K.ff(Li.Le(2n+l, 0n), Equal.sym(Bool, True{}, False{}, e))
    case 1n+(+p) 0n:
      K.le.add(1n, p)
    case 1n+p 1n+l:
      above(p, l, e, n)

# the word i of the slice of another lane
def other(b: Bool, +l: Nat, +p: Nat, +two: Nat, +i: Nat, +e: {Nat.is_lt(p, l) == b : Bool}, +n: {Nat.is_eq(p, l) == False{} : Bool}, +hi: Li.Le(1n+i, Sl.Slice.size(two))) -> Out(l, two, Nat.add(Nat.mul(p, Sl.Slice.size(two)), i)):
  match b:
    case True{}:
      +z = Sl.Slice.size(two)
      Inl{K.le.trans(1n+Nat.add(Nat.mul(p, z), i), Nat.mul(1n+p, z), Nat.mul(l, z), up(p, z, i, hi), times(1n+p, l, z, K.lt.le(p, l, e)))}
    case False{}:
      +z = Sl.Slice.size(two)
      Inr{K.le.trans(Nat.add(Nat.mul(l, z), z), Nat.mul(p, z), Nat.add(Nat.mul(p, z), i), (%K.add.comm(z, Nat.mul(l, z)) : Li.Le(_, Nat.mul(p, z)); times(1n+l, p, z, above(p, l, e, n))), K.le.add(Nat.mul(p, z), i))}
