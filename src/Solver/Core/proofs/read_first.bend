import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as Nu
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk
import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D
import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_number.bend as Rm
import ./read_named.bend as Rd
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./subst_terms.bend as Tms
import ./store_two.bend as Tw
import ./store_loose.bend as Lo
import ./store_bits.bend as B
import ./read_token.bend as Rt
import ./read_begin.bend as Be

# The names of a new reader
# =========================

# the tables of the names are full, or they have the names of known.bend as the numbers 1 to 11
type First<-e: Nat, -r: R.Names> is Data:
  First.no{n: Da.NM, eq: {r == Da.na(n) : R.Names}, z: {Ov.NM.room(n) == 0 : U32}}
  First.on{n: Da.NM, l: Se.Lts, eq: {r == Da.na(n) : R.Names}, tb: Rn.Tb<n, l, Con{Nil{}, Kt.Kt.names()}, e>}

def first_of(-e: Nat, -r: R.Names, h: Be.Added<Con{Nil{}, Kt.Kt.names()}, e, r>) -> First<e, r>:
  match h:
    case Be.Added.no{n, eq, z}:
      First.no{n, eq, z}
    case Be.Added.on{n, l, eq, tb}:
      First.on{n, l, eq, tb}

def first(+letters: Nat, +names: Nat, +hl: {Nat.is_le(letters, 24n) == True{} : Bool}, +hn: {Nat.is_le(names, 24n) == True{} : Bool}) -> First<names, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names))>:
  first_of(names, Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names)), Be.begun(letters, names, hl, hn))
