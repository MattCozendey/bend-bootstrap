# The laws of the compiler for many lanes speak of a real program
# ===============================================================
#
# lanes_compiled.bend has premises about the book and its code: it is small, the program has many lanes, and the linker gives the code. All of them hold for the book of lanes_real_book.bend, which has a fork.
# Only the number of pages stays free, as each host chooses it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Build/impl.bend as Bd
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/boot_line.bend as Ln
import ../../Link/proofs/rel.bend as Re
import ./lanes_compiled.bend as Lc
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_made_runs.bend as Mr
import ./lanes_real_book.bend as Rb

# all premises about the book ds and the code
def Premises(+n: Nat, +ds: List<&2, Bk.Def>, +code: List<&2, U32>) -> Data:
  K.P2(Lc.Small(ds), K.P2({Mr.Many(Mr.Rts(), n, ds) == True{} : Bool}, Lk2.Coded(Ld.Got(n, ds), True{}, code)))

def small() -> Lc.Small(Rb.Defs()):
  {==}

def premises.of(+n: Nat, +ds: List<&2, Bk.Def>, +s: Lc.Small(ds), t: Rb.Taken(ds, Bd.Known.of(~Tune.limits(), n, ds))) -> Sigma<&2, &2, List<&2, U32>, code => Premises(n, ds, code)>:
  (m, c) = t
  (+code, e) = c
  (code, (s, (m, e)))

# FACT: they hold for the real book
def premises() -> Sigma<&2, &2, List<&2, U32>, code => Premises(1000n, Rb.Defs(), code)>:
  premises.of(1000n, Rb.Defs(), small(), Rb.taken())

# What the laws say then
# ----------------------

def Says(+n: Nat, +ds: List<&2, Bk.Def>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<List<&2, U32>, code => Ld.Whole(n, ds, code, nf, rounds, grows, i, qs, most) & Mr.Does(Mr.Rts(), n, ds, Mr.Many(Mr.Rts(), n, ds), code, nf, rounds, grows, i, qs, most)>

def says.of(+n: Nat, +ds: List<&2, Bk.Def>, +nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}, h: Sigma<&2, &2, List<&2, U32>, code => Premises(n, ds, code)>) -> Says(n, ds, nf, rounds, grows, i, qs, most):
  (+code, (+s, (+m, +e))) = h
  (code, (Lc.whole(n, ds, s, code, nf, rounds, grows, i, qs, most, hm, e),
    Lc.made(n, ds, s, code, nf, rounds, grows, i, qs, most, hm, (%Equal.sym(Bool, Mr.Many(Mr.Rts(), n, ds), True{}, m) : Lk2.Coded(Ld.Got(n, ds), _, code); e))))

# FACT: `whole` and `made` hold for the real book, for each host with fewer than 2^16 pages
def says(+nf: Nat, +rounds: List<&2, Sv.Spirv.Round>, +grows: Ln.Grants(), +i: Re.Bs(), +qs: Md.Bytes(), +most: U32, +hm: {U32.is_lt(most, 65536) == True{} : Bool}) -> Says(1000n, Rb.Defs(), nf, rounds, grows, i, qs, most):
  says.of(1000n, Rb.Defs(), nf, rounds, grows, i, qs, most, hm, premises())
