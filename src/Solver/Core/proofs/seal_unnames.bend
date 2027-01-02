import Base
import ../../../Book/impl.bend as Bk
import ./meaning.bend as Mg
import ./state.bend as St
import ./part_cut.bend as Pc

import ./seal_names.bend as Sn
import ./carry.bend as Ca

# The mark taken away again
# =========================
#
# The names N and the names with the mark (Sn.Shuts) have the same names and cuts past the first one, so what a term means
# under the marked names it means under N

def carried(-N: Mg.Names, s: Pc.Split<N>) -> Ca.Carry<Sn.Shuts(N), N, Ca.Kept.all{}>:
  match s:
    case Pc.Split{+k0, +A, +e}:
      Ca.Carry{Sn.Marked(k0), k0, A, Nil{}, (%Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Sn.Shuts(_) == Con{Sn.Marked(k0), A} : Mg.Names}; {==}),
        (%Equal.sym(Mg.Names, List.append(&2, Mg.Name, A, Nil{}), A, Ca.app_nil(A)) : {N == Con{k0, _} : Mg.Names}; e),
        Ca.Cutter.same{Equal.sym(Mg.Name, Ca.Tail(Sn.Marked(k0)), Ca.Tail(k0), Sn.tail_marked(k0)), {==}}}
# what a term means under the names with the mark, it means under the names
def is_unshut(-N: Mg.Names, +no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<Sn.Shuts(N), w, t, T>) -> Mg.Is<N, w, t, T>:
  Ca.carry(Sn.Shuts(N), N, Ca.Kept.all{}, carried(N, Pc.split(N, no)), Sn.names_shut(N, no), w, t, T, p, {==})
def has_unshut(-N: Mg.Names, s: Pc.Split<N>, -x: U32, h: {Mg.Names.has(Sn.Shuts(N), x) == True{} : Bool}) -> {Mg.Names.has(N, x) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Mg.Name, N), List.length(&2, Mg.Name, Sn.Shuts(N)), Sn.len_shut(N, s)) : {Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), _)) == True{} : Bool}
  h

