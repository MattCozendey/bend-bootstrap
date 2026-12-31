import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/near.bend as Nr
import ./lanes_links.bend as Ln
import ./lanes_make_words.bend as Mw

# Runs that write only words of the first lane leave the slices of the others
# ===========================================================================
#
# Near of ../../Machine/proofs/near.bend, on the areas of ./lanes_links.bend: the words of the machine and the links of the first lane. Here: what the lanes show on their boards stays (shown).

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

def weak(+a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

# all slices are words of 32 bits
def Fit(+two: Nat) -> Data:
  {Nu.fits(Nm.n32(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}

def sym(b: Bool, +i: U32, +j: U32, e: {U32.is_eq(i, j) == b : Bool}, h: {U32.is_eq(j, i) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_eq(j, i), False{}, Equal.sym(Bool, U32.is_eq(j, i), True{}, (%No.eq.of(i, j, e) : {U32.is_eq(_, i) == True{} : Bool}; No.eq.same(i))), h)

# the word n of the first slice is not the word i of the slice of a later lane
def apart(+two: Nat, +l: Nat, +n: Nat, +i: Nat, +f: Fit(two), +hl: Li.Le(1n, l), +h6: Li.Le(1n+l, 64n), +hn: Li.Le(1n+n, Sl.Slice.size(two)), +hi: Li.Le(1n+i, Sl.Slice.size(two))) -> {U32.is_eq(Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)), Gr.U(n)) == False{} : Bool}:
  +p = Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)
  +lt = {Sl.lanes.apart(0n, l, two, n, i, hl, hn) : Li.Le(1n+n, p)}
  +le = {Sl.lanes.inside(l, 64n, two, i, Nat.mul(64n, Sl.Slice.size(two)), h6, hi, K.le.refl(Nat.mul(64n, Sl.Slice.size(two)))) : Li.Le(1n+p, Nat.mul(64n, Sl.Slice.size(two)))}
  +fp = {Nu.fits.le(Nm.n32(), p, Nat.mul(64n, Sl.Slice.size(two)), weak(p, Nat.mul(64n, Sl.Slice.size(two)), le), f) : Sc.Yes(Nu.fits(Nm.n32(), p))}
  sym(U32.is_eq(Gr.U(p), Gr.U(n)), Gr.U(p), Gr.U(n), {==}, Sv.u.ne.if(U32.is_eq(Gr.U(n), Gr.U(p)), n, p, Nu.fits.le(Nm.n32(), n, p, weak(n, p, lt), fp), fp, K.le.lt(n, p, lt), {==}))

def not(b: Bool, e: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, e)

# each of the words is one of the machine, or a link
def Firsts(ws: V.Cells(), +rs: Ar.Areas()) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      Ar.Has(rs, r, q) && Firsts(rest, rs)

def At(+two: Nat, +l: Nat, +i: Nat) -> U32:
  Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i))

def less(+q: U32, h: {U32.is_lt(q, 128) == True{} : Bool}) -> Li.Le(1n+U32.to_nat(q), 128n):
  K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, h))

def in.first(+two: Nat, +n: Nat, +h: Li.Le(1n+n, 128n)) -> Li.Le(1n+n, Sl.Slice.size(two)):
  K.le.trans(1n+n, 128n, Sl.Slice.size(two), h, {==})

def first.at(+q: U32) -> {Gr.U(U32.to_nat(q)) == U32.add(0, U32.add(0, q)) : U32}:
  %Equal.sym(U32, U32.add(0, U32.add(0, q)), U32.add(0, q), Gr.zero.l(U32.add(0, q))) : {Gr.U(U32.to_nat(q)) == _ : U32}
  %Equal.sym(U32, U32.add(0, q), q, Gr.zero.l(q)) : {Gr.U(U32.to_nat(q)) == _ : U32}
  Ar.as.nat(q)

def link.at(+two: Nat, +n: Nat) -> {Gr.U(Nat.add(Sl.Slice.links(two), n)) == U32.add(0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(n))) : U32}:
  %Equal.sym(U32, U32.add(0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(n))), U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(n)), Gr.zero.l(U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(n)))) : {Gr.U(Nat.add(Sl.Slice.links(two), n)) == _ : U32}
  %Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : {Gr.U(Nat.add(Sl.Slice.links(two), n)) == U32.add(Gr.U(_), Gr.U(n)) : U32}
  Gr.nat(Sl.Slice.links(two), n)

def cell(r: Nat, +q: U32, +two: Nat, +l: Nat, +i: Nat, +f: Fit(two), +hl: Li.Le(1n, l), +h6: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, Sl.Slice.size(two)), h: {Ar.Has(Rs(two), r, q) == True{} : Bool}) -> {W.Apart(Ar.Buf(Rs(two), r), Ar.Addr(Rs(two), 0, r, q), 0, At(two, l, i)) == True{} : Bool}:
  match r:
    case 0n:
      +n = U32.to_nat(q)
      +e = {first.at(q) : {Gr.U(n) == U32.add(0, U32.add(0, q)) : U32}}
      not(U32.is_eq(At(two, l, i), U32.add(0, U32.add(0, q))), (%e : {U32.is_eq(At(two, l, i), _) == False{} : Bool}; apart(two, l, n, i, f, hl, h6, in.first(two, n, less(q, h)), hi)))
    case 1n+(0n):
      +n = U32.to_nat(q)
      +z = Gr.U(Nat.double(Ln.Halves(two)))
      +e = {(%Ar.as.nat(q) : {Gr.U(Nat.add(Sl.Slice.links(two), n)) == U32.add(0, U32.add(z, _)) : U32}; link.at(two, n)) : {Gr.U(Nat.add(Sl.Slice.links(two), n)) == U32.add(0, U32.add(z, q)) : U32}}
      not(U32.is_eq(At(two, l, i), U32.add(0, U32.add(z, q))), (%e : {U32.is_eq(At(two, l, i), _) == False{} : Bool}; apart(two, l, Nat.add(Sl.Slice.links(two), n), i, f, hl, h6, Sl.link.word(two, n, less(q, h)), hi)))
    case 1n+(1n+(+m)):
      K.lt.zero({W.Apart(Ar.Buf(Rs(two), 1n+(1n+m)), Ar.Addr(Rs(two), 0, 1n+(1n+m), q), 0, At(two, l, i)) == True{} : Bool}, m, K.and.l(Nat.is_lt(1n+(1n+m), List.length(&2, Ar.Area, Rs(two))), U32.is_lt(q, Ar.Area.n(Ar.Nth(Rs(two), 1n+(1n+m)))), h))

def miss(ws: V.Cells(), +two: Nat, +l: Nat, +i: Nat, +f: Fit(two), +hl: Li.Le(1n, l), +h6: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, Sl.Slice.size(two)), +h: {Firsts(ws, Rs(two)) == True{} : Bool}) -> R.Miss(ws, Rs(two), 0, 0, At(two, l, i)):
  match ws:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest}:
      (cell(r, q, two, l, i, f, hl, h6, hi, K.and.l(Ar.Has(Rs(two), r, q), Firsts(rest, Rs(two)), h)), miss(rest, two, l, i, f, hl, h6, hi, K.and.r(Ar.Has(Rs(two), r, q), Firsts(rest, Rs(two)), h)))

# THE LINK i OF ANY LANE STAYS, when that of the first lane is none of ws
def slot(l: Nat, +k: Nat, +two: Nat, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +sm: Sw.Small(two), +f: Fit(two), +h6: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), +hw: {Firsts(ws, Rs(two)) == True{} : Bool}, +g: {Ar.Has(Rs(two), 1n, Gr.U(i)) == True{} : Bool}, +fr: {Mw.Free(ws, 1n, Gr.U(i), Rs(two)) == True{} : Bool}, +h: Nr.Near(k, Rs(two), 0, ws, bs, cs)) -> {Bt.Slot(cs, two, l, i) == Bt.Slot(bs, two, l, i) : Maybe<&2, U32>}:
  match l:
    case 0n:
      +a = Ar.Addr(Rs(two), 0, 1n, Gr.U(i))
      +e = {Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), a, link.at(two, i)) : {a == Gr.U(Nat.add(Sl.Slice.links(two), i)) : U32}}
      %e : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
      K.p2.fst({Me.Read(cs, 0, a) == Me.Read(bs, 0, a) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(k, Rs(two), 0, ws, bs, cs, Ln.fine(two, sm), 0, a, Mw.misses(ws, 1n, Gr.U(i), Rs(two), Ln.fine(two, sm), g, {==}, fr), h))
    case 1n+(+p):
      +j = Nat.add(Sl.Slice.links(two), i)
      K.p2.fst({Me.Read(cs, 0, At(two, 1n+p, j)) == Me.Read(bs, 0, At(two, 1n+p, j)) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(k, Rs(two), 0, ws, bs, cs, Ln.fine(two, sm), 0, At(two, 1n+p, j), miss(ws, two, 1n+p, j, f, K.le.of_zero(p), h6, Sl.link.word(two, i, hi), hw), h))

# WHAT THE LANES SHOW STAYS
def shown(xs: List<&2, U32>, +l: Nat, +k: Nat, +two: Nat, +ws: V.Cells(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +e: U32, +sm: Sw.Small(two), +f: Fit(two), +h6: Li.Le(Nat.add(List.length(&2, U32, xs), l), 64n), +hw: {Firsts(ws, Rs(two)) == True{} : Bool}, +hi: Li.Le(1n+Bt.Place(b, 0n), 128n), +g: {Ar.Has(Rs(two), 1n, Gr.U(Bt.Place(b, 0n))) == True{} : Bool}, +fr: {Mw.Free(ws, 1n, Gr.U(Bt.Place(b, 0n)), Rs(two)) == True{} : Bool}, +h: Nr.Near(k, Rs(two), 0, ws, bs, cs), s: Bt.Shown(xs, l, bs, two, b, e)) -> Bt.Shown(xs, l, cs, two, b, e):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{(+w, (+a, +c)), t}:
      +n = List.length(&2, U32, rest)
      ((w, (Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, Bt.Place(b, 0n)), Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{w}, slot(l, k, two, ws, bs, cs, Bt.Place(b, 0n), sm, f, K.le.trans(1n+l, 1n+Nat.add(n, l), 64n, K.le.right(n, l), h6), hi, hw, g, fr, h), a), c)),
        shown(rest, 1n+l, k, two, ws, bs, cs, b, e, sm, f, (%Li.lineq([n, l], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}) : Li.Le(_, 64n); h6), hw, hi, g, fr, h, t))
