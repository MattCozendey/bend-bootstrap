import Base
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_new.bend as Be
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/nums.bend as Nu

# The names of a new reader
# =========================

# the tables of the names are full, or they have the names of known.bend as the numbers 1 to 20
type First<-e: Nat, -r: R.Names> is Data:
  First.no{n: Da.NM, eq: {r == Da.na(n) : R.Names}, z: {Ov.NM.room(n) == 0 : U32}}
  First.on{n: Da.NM, l: Se.Lts, eq: {r == Da.na(n) : R.Names}, tb: Rn.Tb<n, l, Con{Nil{}, Kt.Kt.names()}, e>}

def first_of(-e: Nat, -r: R.Names, h: Be.Added<Con{Nil{}, Kt.Kt.names()}, e, r>) -> First<e, r>:
  match h:
    case Be.Added.no{n, eq, z}:
      First.no{n, eq, z}
    case Be.Added.on{n, l, eq, tb}:
      First.on{n, l, eq, tb}

def first(+letters: Nat, +names: Nat, +hl: Bo.True(Nat.is_le(letters, Nu.n24())), +hn: Bo.True(Nat.is_le(names, Nu.n24()))) -> First<names, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names))>:
  first_of(names, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names)), Be.begun(letters, names, hl, hn))
