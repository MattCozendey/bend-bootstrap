import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ./meaning.bend as Mg
import ./state.bend as St



import ./known_terms.bend as Kt

import ../solver_laws.bend as Lw
import ./carry.bend as Ca
import ../../../Shared/proofs/kit.bend as K

# A proof with a cut
# ==================
#
# ks: names. The numbers of the other names are cut. A term whose names are in ks keeps its number.

def Ks() -> Data:
  List<&2, Mg.Name>

# a byte for each name of M: 0 when it is in ks

def Cuts(N: Mg.Names, +ks: Ks()) -> Mg.Names:
  match N:
    case Nil{}:
      N
    case Con{_, +rest}:
      Con{Con{Ca.byte(True{}), Ca.Mask(rest, ks)}, rest}

# the names of N, whose number 0 has the entry k0
type Split<-N: Mg.Names> is Data:
  Split{k0: Mg.Name, A: Mg.Names, e: {N == Con{k0, A} : Mg.Names}}

def split(-N: Mg.Names, no: St.NamesOk<N>) -> Split<N>:
  match no:
    case St.NamesOk{k0, more, eq, _, _}:
      Split{k0, Kt.append.of2(more), eq}

# a number that is not 0 has one before it

# the cut names carry what N says within ks
def carried(-N: Mg.Names, s: Split<N>, +ks: Ks()) -> Ca.Carry<N, Cuts(N, ks), Ca.Kept.in{ks}>:
  match s:
    case Split{+k0, +A, +e}:
      Ca.Carry{k0, Con{Ca.byte(True{}), Ca.Mask(A, ks)}, A, Nil{}, e, (%Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Cuts(_, ks) == Con{Con{Ca.byte(True{}), Ca.Mask(A, ks)}, List.append(&2, Mg.Name, A, Nil{})} : Mg.Names}; %Equal.sym(Mg.Names, List.append(&2, Mg.Name, A, Nil{}), A, Ca.app_nil(A)) : {Con{Con{Ca.byte(True{}), Ca.Mask(A, ks)}, A} == Con{Con{Ca.byte(True{}), Ca.Mask(A, ks)}, _} : Mg.Names}; {==}), Ca.Cutter.out{ks, {==}, {==}}}

def get_cut(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, h: K.Yes(Mg.Names.has(N, x))) -> {Mg.Names.get(Cuts(N, ks), x) == Mg.Names.get(N, x) : Mg.Name}:
  Ca.get(N, Cuts(N, ks), Ca.Kept.in{ks}, carried(N, s, ks), x, h)

def len_cut(-N: Mg.Names, s: Split<N>, -ks: Ks()) -> {List.length(&2, Mg.Name, N) == List.length(&2, Mg.Name, Cuts(N, ks)) : Nat}:
  match s:
    case Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {List.length(&2, Mg.Name, _) == List.length(&2, Mg.Name, Cuts(_, ks)) : Nat}
      {==}

# a cut has not the mark of a check that opens no opaque def
def shut_cut(-N: Mg.Names, s: Split<N>, -ks: Ks()) -> K.No(St.Shut(Cuts(N, ks))):
  match s:
    case Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : K.No(St.Shut(Cuts(_, ks)))
      {==}

def has_cut(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, h: K.Yes(Mg.Names.has(N, x))) -> K.Yes(Mg.Names.has(Cuts(N, ks), x)):
  Ca.has(N, Cuts(N, ks), Ca.Kept.in{ks}, carried(N, s, ks), x, h)

# a number is cut when its name is not in ks

def cut_is(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, +h: K.Yes(Mg.Names.has(N, x))) -> {Mg.Names.cut(Cuts(N, ks), x) == Bool.not(Th.Names.has(ks, Mg.Names.get(N, x))) : Bool}:
  Ca.cut(N, Cuts(N, ks), Ca.Kept.in{ks}, carried(N, s, ks), x, h)

def cut_yes(-N: Mg.Names, s: Split<N>, +ks: Ks(), +x: U32, h: K.Yes(Mg.Names.has(N, x)), hk: K.No(Th.Names.has(ks, Mg.Names.get(N, x)))) -> K.Yes(Mg.Names.cut(Cuts(N, ks), x)):
  Equal.trans(Bool, Mg.Names.cut(Cuts(N, ks), x), Bool.not(Th.Names.has(ks, Mg.Names.get(N, x))), True{}, cut_is(N, s, ks, x, h),
    (%Equal.sym(Bool, Th.Names.has(ks, Mg.Names.get(N, x)), False{}, hk) : K.Yes(Bool.not(_)); {==}))

# the names stay good
def names_cut(-N: Mg.Names, no: St.NamesOk<N>, +ks: Ks()) -> St.NamesOk<Cuts(N, ks)>:
  match no:
    case St.NamesOk{+k0, +more, eq, df, so}:
      +A = Kt.append.of2(more)
      St.NamesOk{Con{Ca.byte(True{}), Ca.Mask(A, ks)}, more, (%Equal.sym(Mg.Names, N, Con{k0, A}, eq) : {Cuts(_, ks) == Con{Con{Ca.byte(True{}), Ca.Mask(A, ks)}, A} : Mg.Names}; {==}), df, so}

# The names of a part
# -------------------

def W(T: Bk.Term, ks: Ks()) -> Data:
  K.Yes(Lw.Term.within(T, ks))

# Its numbers
# -----------

def is_cut(-N: Mg.Names, +no: St.NamesOk<N>, +ks: Ks(), -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: W(T, ks)) -> Mg.Is<Cuts(N, ks), w, t, T>:
  Ca.carry(N, Cuts(N, ks), Ca.Kept.in{ks}, carried(N, split(N, no), ks), no, w, t, T, p, h)

type Live<-t: U32> is Data:
  Live{u: U32, e: {u == t : U32}}

