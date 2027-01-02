import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ./meaning.bend as Mg
import ./state.bend as St


import ./known_terms.bend as Kt

import ./part_cut.bend as Pc
import ./carry.bend as Ca
import ../../../Shared/proofs/kit.bend as K

# The mark that no check opens an opaque def
# =========================================

def Marked(k: Mg.Name) -> Mg.Name:
  match k:
    case Nil{}:
      Con{Sd.Byte.from_u32(1), k}
    case Con{_, rest}:
      Con{Sd.Byte.from_u32(1), rest}

# the names N with the mark (St.Shut), and the same cuts
def Shuts(N: Mg.Names) -> Mg.Names:
  match N:
    case Nil{}:
      N
    case Con{k, rest}:
      Con{Marked(k), rest}

def shut_is(-N: Mg.Names, s: Pc.Split<N>) -> K.Yes(St.Shut(Shuts(N))):
  match s:
    case Pc.Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : K.Yes(St.Shut(Shuts(_)))
      {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @k2: Mg.Name -> K.Yes(Mg.Cut.at(Marked(k2), 0n))}(k0)

def tail_marked(k: Mg.Name) -> {Ca.Tail(Marked(k)) == Ca.Tail(k) : Mg.Name}:
  match k:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the names with the mark carry what N says
def carried(-N: Mg.Names, s: Pc.Split<N>) -> Ca.Carry<N, Shuts(N), Ca.Kept.all{}>:
  match s:
    case Pc.Split{+k0, +A, +e}:
      Ca.Carry{k0, Marked(k0), A, Nil{}, e, (%Equal.sym(Mg.Names, N, Con{k0, A}, e) : {Shuts(_) == Con{Marked(k0), List.append(&2, Mg.Name, A, Nil{})} : Mg.Names}; %Equal.sym(Mg.Names, List.append(&2, Mg.Name, A, Nil{}), A, Ca.app_nil(A)) : {Con{Marked(k0), A} == Con{Marked(k0), _} : Mg.Names}; {==}), Ca.Cutter.same{tail_marked(k0), {==}}}

# the cuts are the same

def cut_shut(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: K.Yes(Mg.Names.has(N, x))) -> {Mg.Names.cut(Shuts(N), x) == Mg.Names.cut(N, x) : Bool}:
  Ca.cut(N, Shuts(N), Ca.Kept.all{}, carried(N, s), x, h)

def is_open(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: K.Yes(Mg.Names.has(N, x)), cu: K.No(Mg.Names.cut(N, x))) -> K.No(Mg.Names.cut(Shuts(N), x)):
  %cu : {Mg.Names.cut(Shuts(N), x) == _ : Bool}
  cut_shut(N, s, x, h)

def get_shut(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: K.Yes(Mg.Names.has(N, x))) -> {Mg.Names.get(Shuts(N), x) == Mg.Names.get(N, x) : Mg.Name}:
  Ca.get(N, Shuts(N), Ca.Kept.all{}, carried(N, s), x, h)

def len_shut(-N: Mg.Names, s: Pc.Split<N>) -> {List.length(&2, Mg.Name, N) == List.length(&2, Mg.Name, Shuts(N)) : Nat}:
  match s:
    case Pc.Split{k0, A, e}:
      %Equal.sym(Mg.Names, N, Con{k0, A}, e) : {List.length(&2, Mg.Name, _) == List.length(&2, Mg.Name, Shuts(_)) : Nat}
      {==}

def has_shut(-N: Mg.Names, s: Pc.Split<N>, +x: U32, h: K.Yes(Mg.Names.has(N, x))) -> K.Yes(Mg.Names.has(Shuts(N), x)):
  Ca.has(N, Shuts(N), Ca.Kept.all{}, carried(N, s), x, h)

def names_shut(-N: Mg.Names, no: St.NamesOk<N>) -> St.NamesOk<Shuts(N)>:
  match no:
    case St.NamesOk{+k0, +more, eq, df, so}:
      +A = Kt.append.of2(more)
      St.NamesOk{Marked(k0), more, (%Equal.sym(Mg.Names, N, Con{k0, A}, eq) : {Shuts(_) == Con{Marked(k0), A} : Mg.Names}; {==}), df, so}

def is_shut(-N: Mg.Names, +no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>) -> Mg.Is<Shuts(N), w, t, T>:
  Ca.carry(N, Shuts(N), Ca.Kept.all{}, carried(N, Pc.split(N, no)), no, w, t, T, p, {==})

