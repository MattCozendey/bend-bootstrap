# Where the memory of the first lane ends
# =======================================
#
# N.Check.ends of lanes_now.bend says that the memory has not got shorter since the checkpoint. The word 14 of the lane is its end, as an address.
#
#   place   two places below 2^29 with the same address are one
#   near    a place in the pages that there can be is one of these (Cc.Low), and so is one that a word of the lane has, when its high half is 0 (high)
#   later   a turn that puts a later end there: Ends.up of lanes_ground.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/eight.bend as Eg
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/ops_base.bend as Ob
import ../../Link/proofs/tests.bend as Tt
import ../../Link/proofs/turn.bend as Tn
import ./lanes_clean_code.bend as Cc
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_ground.bend as E

# LEMMA
def place(+a: Nat, +b: Nat, la: Cc.Low(a), lb: Cc.Low(b), e: {Cd.Low8(a) == Cd.Low8(b) : U32}) -> {a == b : Nat}:
  (+fa, +za) = la
  (+fb, +zb) = lb
  K.eq.nat(a, b, (%Tt.adr.eq(a, b, fa, fb) : {_ == True{} : Bool};
    %Equal.sym(U32, U32.shrn(U32.from_nat(a), Nm.n29()), 0, za) : {Bool.and(U32.is_eq(Cd.Low8(a), Cd.Low8(b)), U32.is_eq(_, U32.shrn(U32.from_nat(b), Nm.n29()))) == True{} : Bool};
    %Equal.sym(U32, U32.shrn(U32.from_nat(b), Nm.n29()), 0, zb) : {Bool.and(U32.is_eq(Cd.Low8(a), Cd.Low8(b)), U32.is_eq(0, _)) == True{} : Bool};
    %Equal.sym(U32, Cd.Low8(a), Cd.Low8(b), e) : {Bool.and(U32.is_eq(_, Cd.Low8(b)), U32.is_eq(0, 0)) == True{} : Bool};
    %Equal.sym(Bool, U32.is_eq(Cd.Low8(b), Cd.Low8(b)), True{}, Q.eq.same(Cd.Low8(b))) : {Bool.and(_, U32.is_eq(0, 0)) == True{} : Bool};
    {==}))

# LEMMA
def near(+a: Nat, +h: Mn.Near(a)) -> Cc.Low(a):
  (Eg.small.fits(a, Mp.fits8(a, h)), Tn.adr.hi.zero(a, Mp.fits8(a, h)))

def half(n: Lr.Nums, +a: Nat, +lo: U32, +hi: U32, r: Lr.Is(n, Nt.Wd.adr{a}, lo, hi)) -> {hi == U32.shrn(U32.from_nat(a), Nm.n29()) : U32}:
  match n r:
    case Lr.Nums{_, _, _} Tuple{_, Tuple{_, h}}:
      h

# LEMMA
def high(+n: Lr.Nums, +a: Nat, +v: Mm.Buffers, +i: Nat, z: {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}, h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, i)) -> Cc.Low(a):
  match h:
    case (+lo, (+hi, (+r, (_, y)))):
      (Ob.adr.fits.of(n, a, lo, hi, r), Equal.trans(U32, U32.shrn(U32.from_nat(a), Nm.n29()), hi, 0, Equal.sym(U32, hi, U32.shrn(U32.from_nat(a), Nm.n29()), half(n, a, lo, hi, r)),
        K.some.inj(U32, hi, 0, Equal.trans(Maybe<&2, U32>, Some{hi}, Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{0}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{hi}, y), z))))

def same(+v: Mm.Buffers, +e: Nat, +x: Nat, a: Cc.Adr(v, 14n, e), b: Cc.Adr(v, 14n, x)) -> {Cd.Low8(e) == Cd.Low8(x) : U32}:
  (p, _) = a
  (q, _) = b
  K.some.inj(U32, Cd.Low8(e), Cd.Low8(x), Equal.trans(Maybe<&2, U32>, Some{Cd.Low8(e)}, Me.Read(v, 0, Ls.At(14n)), Some{Cd.Low8(x)}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Ls.At(14n)), Some{Cd.Low8(e)}, p), q))

# LEMMA. x, y: the ends before and after
def later(+v: Mm.Buffers, +w: Mm.Buffers, +x: Nat, +y: Nat, +ax: Cc.Adr(v, 14n, x), +lx: Cc.Low(x), +ay: Cc.Adr(w, 14n, y), +ly: Cc.Low(y), +le: Gc.Le(x, y)) -> E.Ends.up(v, w):
  +e => a => i => (y, (ay, (ly, (%Equal.sym(Nat, e, x, place(e, x, i, lx, same(v, e, x, a, ax))) : Gc.Le(_, y); le))))
