# arr_made.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/arr_made.bend as Me0
import ./plain_arr_seal.bend as Ase0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_fill.bend as Af
import ../../../../../Compiler/Runtime/proofs/arr_seal.bend as Ase
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9

def seal.born(+own9: Gv9.Low, +q: Nat, +t: A.Sh, +b0: Nat, +o: Bool, +k: Nat, +es: List<&2, A.Row()>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +b: Nat, +fs: List<&2, Nt.Fun>, +found: Ase.Seal.found(fs), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)),
  +flat: A.Flat.is(f, ds, max), +place: Af.Place(ds, Nt.Flat.ws(f), Ase.Size(t, Nt.Flat.size(k)), b), +fresh: Ase.Fresh(t, k, es), els: A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), +hi: Sp.Le(Nat.add(Ase.Size(t, Nt.Flat.size(k)), b), A.Flat.end(f)), ez: {z == A.Els.tree(t, k, 0n, es) : Sp.Tree}) ->
  Me0.Born(ds, max, s, Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), k, z):
  Me0.seal.born.of(t, k, es, z, ds, max, s, Ase0.Seal.run(own9, 2n+q, b, Nt.Flat.size(k), t, b0, o, s, fs), b, fresh, ez, Ase0.seal.is(own9, q, t, b0, o, k, es, ds, max, s, f, b, fs, found, hf, c, flat, place, fresh, els, hi))
