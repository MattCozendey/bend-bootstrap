# A guard that forbids nothing, on the resident SPIR-V machine
# ============================================================
#
# The machine looks at the ranges and the views of the pair only with Live.safe. So with a guard that forbids nothing it does what it
# does in a pair without ranges.
# LEMMA drive.same: so with Free of the guard, for each machine, window, input and fuel.
# LEMMA drive.is_free: so with the premise of raw_loop.bend.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/tree.bend as Tr
import ../../../Pair/Model/host.bend as H
import ../../../Pair/Model/proofs/free.bend as Fr
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../shared/shared/syntax.bend as Sx
import ../shared/memory.bend as Mm
import ../shared/lane.bend as Ln
import ../shared/dispatch.bend as Ds
import ../impl.bend as S
import ../host.bend as Sh
import ./guard.bend as Gu


def and.same(a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {(a && c) == (b && d) : Bool}:
  %e : {(a && c) == (_ && d) : Bool}
  %f : {(a && c) == (a && _) : Bool}
  {==}

def outside.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +lo: Nat, +hi: Nat, +at: Nat, +n: Nat) -> {Sh.Spirv.outside(H.Live{k, t, ps}, lo, hi, at, n) == Sh.Spirv.outside(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, lo, hi, at, n) : Bool}:
  Equal.cong(Bool, Bool, z => z && (Nat.is_le(Nat.add(at, n), lo) || Nat.is_le(hi, at)), H.Live.safe(H.Live{k, t, ps}, Nat.mul(4n, at), Nat.mul(4n, n)), H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, Nat.mul(4n, at), Nat.mul(4n, n)), Fr.live.same(k, t, ps, h, Nat.mul(4n, at), Nat.mul(4n, n)))

def leaves.same(xs: List<&2, Ln.Leaf>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +a: U32, +lo: Nat, +hi: Nat) -> {Sh.Spirv.leaves(H.Live{k, t, ps}, xs, a, lo, hi) == Sh.Spirv.leaves(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, xs, a, lo, hi) : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{Ln.Leaf{+o, +j}, +rest}:
      +at = U32.to_nat(Ln.U32.div4(U32.add(a, o)))
      and.same(Sh.Spirv.outside(H.Live{k, t, ps}, lo, hi, at, Sh.Spirv.words(j)), Sh.Spirv.outside(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, lo, hi, at, Sh.Spirv.words(j)), Sh.Spirv.leaves(H.Live{k, t, ps}, rest, a, lo, hi), Sh.Spirv.leaves(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, rest, a, lo, hi),
        outside.same(k, t, ps, h, lo, hi, at, Sh.Spirv.words(j)), leaves.same(rest, k, t, ps, h, a, lo, hi))

# the guard looks at the buffer 1 alone
def buffer.same(i: U32, atomic: Bool, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +a: U32, +y: Sx.Ty, +lo: Nat, +hi: Nat) ->
  {Sh.Spirv.access(H.Live{k, t, ps}, Some{Ln.Pointer{Sx.Place.buffer{i, a}, y}}, lo, hi, atomic) == Sh.Spirv.access(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, Some{Ln.Pointer{Sx.Place.buffer{i, a}, y}}, lo, hi, atomic) : Bool}:
  match i atomic:
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: outside.same(k, t, ps, h, lo, hi, U32.to_nat(Ln.U32.div4(a)), 1n)
    case U32{WCon{False{}, _}} True{}: {==}
    case U32{WCon{True{}, WCon{True{}, _}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{True{}, _}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} True{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: leaves.same(Ln.Layout.of([Sx.Member{y, None{}}]), k, t, ps, h, a, lo, hi)
    case U32{WCon{False{}, _}} False{}: {==}
    case U32{WCon{True{}, WCon{True{}, _}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{True{}, _}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}
    case U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} False{}: {==}

def access.same(p: Maybe<&2, Ln.Pointer>, +atomic: Bool, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +lo: Nat, +hi: Nat) -> {Sh.Spirv.access(H.Live{k, t, ps}, p, lo, hi, atomic) == Sh.Spirv.access(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, p, lo, hi, atomic) : Bool}:
  match p:
    case None{}: {==}
    case Some{Ln.Pointer{Sx.Place.local{_, _}, _}}: {==}
    case Some{Ln.Pointer{Sx.Place.buffer{+i, +a}, +y}}: buffer.same(i, atomic, k, t, ps, h, a, y, lo, hi)

def lane.same(l: Maybe<&2, Ln.Lane>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +c: Ln.Code, +lo: Nat, +hi: Nat) -> {Sh.Spirv.lane(H.Live{k, t, ps}, l, c, lo, hi) == Sh.Spirv.lane(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, l, c, lo, hi) : Bool}:
  match l:
    case None{}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Nil{}, _, _, _}}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Con{Sx.Ins.pure{_, _, _, _, _}, _}, _, _, _}}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Con{Sx.Ins.load{_, _, _, _}, _}, _, _, _}}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Con{Sx.Ins.chain{_, _, _, _}, _}, _, _, _}}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Con{Sx.Ins.length{_, _, _, _}, _}, _, _, _}}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Con{Sx.Ins.call{_, _, _, _}, _}, _, _, _}}: {==}
    case Some{Ln.Lane{_, _, _, _, _, Con{Sx.Ins.variable{_, _, _}, _}, _, _, _}}: {==}
    case Some{Ln.Lane{+me, +vs, +xs, +fs, +b, Con{Sx.Ins.store{+p, +x, +s}, +rest}, +e, +q, +n}}:
      access.same(Ln.Lane.pointer(Ln.Lane{me, vs, xs, fs, b, Con{Sx.Ins.store{p, x, s}, rest}, e, q, n}, c, p), False{}, k, t, ps, h, lo, hi)
    case Some{Ln.Lane{+me, +vs, +xs, +fs, +b, Con{Sx.Ins.copy{+p, +x, +s}, +rest}, +e, +q, +n}}:
      access.same(Ln.Lane.pointer(Ln.Lane{me, vs, xs, fs, b, Con{Sx.Ins.copy{p, x, s}, rest}, e, q, n}, c, p), False{}, k, t, ps, h, lo, hi)
    case Some{Ln.Lane{+me, +vs, +xs, +fs, +b, Con{Sx.Ins.atomic{+r, +y, +o, +p, +s, +zs}, +rest}, +e, +q, +n}}:
      access.same(Ln.Lane.pointer(Ln.Lane{me, vs, xs, fs, b, Con{Sx.Ins.atomic{r, y, o, p, s, zs}, rest}, e, q, n}, c, p), True{}, k, t, ps, h, lo, hi)

def selected.same(w: Sh.Spirv.Window, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +l: Maybe<&2, Ln.Lane>, +c: Ln.Code) -> {Sh.Spirv.selected(H.Live{k, t, ps}, w, l, c) == Sh.Spirv.selected(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, l, c) : Bool}:
  match w:
    case Sh.Spirv.Window.mapped{_, +lo, +hi, _}: lane.same(l, k, t, ps, h, c, lo, hi)
    case Sh.Spirv.Window.local{}: lane.same(l, k, t, ps, h, c, 0n, 0n)
    case Sh.Spirv.Window.request{}: lane.same(l, k, t, ps, h, c, 0n, 0n)

def allowed.same(x: S.Spirv.State, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +w: Sh.Spirv.Window) -> {Sh.Spirv.allowed(H.Live{k, t, ps}, w, x) == Sh.Spirv.allowed(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, x) : Bool}:
  match x:
    case S.Spirv.State{Ds.Run.on{Con{+first, +more}, _}, +c, +order, _, _, _, _}:
      selected.same(w, k, t, ps, h, List.get(&2, Ln.Lane, Con{first, more}, Nat.mod(Maybe.default(&2, Nat, List.head(&2, Nat, order), 0n), 1n+List.length(&2, Ln.Lane, more))), c)
    case S.Spirv.State{Ds.Run.on{Nil{}, +bs}, _, _, _, _, Con{+xs, _}, _}:
      +at = U32.to_nat(S.Spirv.control(bs, 3))
      +size = Nat.mul(4n, Nat.div(3n+List.length(&2, Word(8n), xs), 4n))
      Equal.cong(Bool, Bool, z => Bool.not(U32.is_eq(S.Spirv.control(bs, 0), 1)) || S.Spirv.is_short(xs, S.Spirv.control(bs, 4)) || z, H.Live.safe(H.Live{k, t, ps}, at, size), H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, at, size), Fr.live.same(k, t, ps, h, at, size))
    case S.Spirv.State{Ds.Run.on{Nil{}, _}, _, _, _, _, Nil{}, _}: {==}
    case S.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}: {==}

def step.pick(ok: Bool, -l1: H.Live, -l2: H.Live, -f: Nat, -w: Sh.Spirv.Window, -g: S.Spirv.Host, -x: S.Spirv.State,
  d: {Sh.Spirv.advance(l1, f, Sh.Spirv.window(w, x), g, S.Spirv.step(x, g)) == Sh.Spirv.advance(l2, f, Sh.Spirv.window(w, x), g, S.Spirv.step(x, g)) : Gu.Slice()}) -> {Gu.Step(l1, f, w, g, x, ok) == Gu.Step(l2, f, w, g, x, ok) : Gu.Slice()}:
  match ok:
    case True{}: d
    case False{}: {==}

def step.same(-ok: Bool, +ok2: Bool, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +f: Nat, +w: Sh.Spirv.Window, +g: S.Spirv.Host, +x: S.Spirv.State, e: {ok == ok2 : Bool},
  d: {Sh.Spirv.advance(H.Live{k, t, ps}, f, Sh.Spirv.window(w, x), g, S.Spirv.step(x, g)) == Sh.Spirv.advance(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, f, Sh.Spirv.window(w, x), g, S.Spirv.step(x, g)) : Gu.Slice()}) -> {Gu.Step(H.Live{k, t, ps}, f, w, g, x, ok) == Gu.Step(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, f, w, g, x, ok2) : Gu.Slice()}:
  %Equal.sym(Bool, ok, ok2, e) : {Gu.Step(H.Live{k, t, ps}, f, w, g, x, _) == Gu.Step(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, f, w, g, x, ok2) : Gu.Slice()}
  step.pick(ok2, H.Live{k, t, ps}, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, f, w, g, x, d)

def advance.same(f: Nat, n: S.Spirv.Next, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +w: Sh.Spirv.Window, +g: S.Spirv.Host) -> {Sh.Spirv.advance(H.Live{k, t, ps}, f, w, g, n) == Sh.Spirv.advance(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, f, w, g, n) : Gu.Slice()}:
  match f n:
    case 0n S.Spirv.Next.end{_}: {==}
    case 1n+_ S.Spirv.Next.end{_}: {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Nil{}}}: {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Nil{}}}: {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Nil{}}}}: {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Con{_, _}}}}: {==}
    case 0n S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}: {==}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Nil{}}}}: {==}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, Con{_, _}}}}: {==}
    case 1n+_ S.Spirv.Next.go{S.Spirv.State{_, _, _, _, _, Con{_, _}, Con{_, _}}}: {==}
    case 1n+(+p) S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      step.same(Sh.Spirv.allowed(H.Live{k, t, ps}, w, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}), Sh.Spirv.allowed(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}), k, t, ps, h, p, w, g, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}, allowed.same(S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}, k, t, ps, h, w), advance.same(p, S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}, g), k, t, ps, h, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, Nil{}, Nil{}}), g))
    case 1n+(+p) S.Spirv.Next.go{S.Spirv.State{+r, +c, +order, +rounds, +grows, Con{+i, +more}, Nil{}}}:
      step.same(Sh.Spirv.allowed(H.Live{k, t, ps}, w, S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}), Sh.Spirv.allowed(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}), k, t, ps, h, p, w, g, S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}, allowed.same(S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}, k, t, ps, h, w), advance.same(p, S.Spirv.step(S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}, g), k, t, ps, h, Sh.Spirv.window(w, S.Spirv.State{r, c, order, rounds, grows, Con{i, more}, Nil{}}), g))

def start.same(p: Maybe<&2, S.Spirv.Program>, ok: Bool, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +w: Sh.Spirv.Window, +f: Nat, +m: Word(64n), +groups: Word(16n), +order: List<&2, Nat>, +rounds: Gu.Rounds(), +grows: Gu.Grows(), +bs: List<&2, Word(8n)>) ->
  {Sh.Spirv.start(H.Live{k, t, ps}, w, p, ok, f, m, groups, order, rounds, grows, bs) == Sh.Spirv.start(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, p, ok, f, m, groups, order, rounds, grows, bs) : Gu.Slice()}:
  match p ok:
    case None{} True{}: {==}
    case None{} False{}: {==}
    case Some{_} False{}: {==}
    case Some{S.Spirv.Program{+qs, +code}} True{}:
      +g = {S.Spirv.Host{qs, U32.inc(U32{Sd.Word.pad(16n, 16n, groups)}), S.Spirv.most(m)} : S.Spirv.Host}
      advance.same(f, S.Spirv.dispatch(g, S.Spirv.first(code), order, rounds, grows, [bs], Nil{}), k, t, ps, h, w, g)

# LEMMA
def drive.same(x: Sh.Spirv.Resident, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +w: Sh.Spirv.Window, +f: Nat, +bs: List<&2, Word(8n)>) -> {Sh.Spirv.drive(H.Live{k, t, ps}, w, f, x, bs) == Sh.Spirv.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, f, x, bs) : Gu.Slice()}:
  match x:
    case Sh.Spirv.Resident.new{+o, S.Spirv.Driver{+m, +grows, +ok, +rounds, +groups, +order}}:
      start.same(Maybe.bind(&2, List<&2, U32>, S.Spirv.Program, S.Spirv.words(o), ws => S.Spirv.program(ws)), ok, k, t, ps, h, w, f, m, groups, order, rounds, grows, bs)
    case Sh.Spirv.Resident.live{+g, S.Spirv.State{+r, +c, +order, +rounds, +grows, Nil{}, Nil{}}}:
      advance.same(f, S.Spirv.Next.go{S.Spirv.State{r, c, order, rounds, grows, [bs], Nil{}}}, k, t, ps, h, w, g)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{_, _, _, _, _, Nil{}, Con{_, _}}}: {==}
    case Sh.Spirv.Resident.live{_, S.Spirv.State{_, _, _, _, _, Con{_, _}, _}}: {==}
    case Sh.Spirv.Resident.closed{_}: {==}

# LEMMA
def drive.is_free(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +w: Sh.Spirv.Window, +f: Nat, +x: Sh.Spirv.Resident, +bs: List<&2, Word(8n)>, h: @+a: Nat -> @+n: Nat -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}) ->
  {Sh.Spirv.drive(H.Live{k, t, ps}, w, f, x, bs) == Sh.Spirv.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, w, f, x, bs) : Gu.Slice()}:
  drive.same(x, k, t, ps, Fr.free.of(k, t, ps, h), w, f, bs)
