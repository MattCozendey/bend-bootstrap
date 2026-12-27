# Drive: the table as the list of its entries
# ===========================================
#
# D.Ix.list(es, m) has the m entries of es, the last one first. A table that gets a name,
# or a new entry for one of its names, gives the list that the table of a list gave.

import Base
import ../../shared/wasm/kit.bend as Wk
import ../impl.bend as Dr
import ./den.bend as D
import ./tab_ix.bend as Ix
import ./tab_kit.bend as Tk

def Ents() -> Type:
  List<&2, Dr.Ent>

def Lt(-a: Nat, -b: Nat) -> Data:
  {Nat.is_lt(a, b) == True{} : Bool}

def Entry(m: Maybe<&2, Dr.Ent>) -> Dr.Ent:
  Maybe.default(&2, Dr.Ent, m, Dr.Ent.none())

def gt.ne(q: Nat, i: Nat, h: Lt(q, i)) -> {Nat.is_eq(i, q) == False{} : Bool}:
  match q i:
    case 0n 0n:
      Wk.lt.zero({Nat.is_eq(0n, 0n) == False{} : Bool}, 0n, h)
    case 0n 1n+_:
      {==}
    case 1n+(+q1) 0n:
      Wk.lt.zero({Nat.is_eq(0n, 1n+q1) == False{} : Bool}, 1n+q1, h)
    case 1n+(+q1) 1n+(+i1):
      gt.ne(q1, i1, h)

# the list has the m entries
def list.length(+es: Dr.Ix, m: Nat) -> {m == List.length(&2, Dr.Ent, D.Ix.list(es, m)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, p, List.length(&2, Dr.Ent, D.Ix.list(es, p)), list.length(es, p))

# an entry at i or past it does not change the first p
def list.other(+es: Dr.Ix, +i: Nat, +e: Dr.Ent, p: Nat, +h: {Nat.is_le(p, i) == True{} : Bool}) -> {D.Ix.list(Dr.Ix.set(es, i, e), p) == D.Ix.list(es, p) : Ents()}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, i, e), q), Dr.Ix.get(es, q), Ix.set.other(es, i, q, e, gt.ne(q, i, Wk.le.lt(q, i, h)))) :
        {Con{Entry(_), D.Ix.list(Dr.Ix.set(es, i, e), q)} == Con{Entry(Dr.Ix.get(es, q)), D.Ix.list(es, q)} : Ents()}
      %Equal.sym(Ents(), D.Ix.list(Dr.Ix.set(es, i, e), q), D.Ix.list(es, q), list.other(es, i, e, q, Wk.lt.weak(q, i, Wk.le.lt(q, i, h)))) :
        {Con{Entry(Dr.Ix.get(es, q)), _} == Con{Entry(Dr.Ix.get(es, q)), D.Ix.list(es, q)} : Ents()}
      {==}

# a new name m
def list.push(+es: Dr.Ix, +m: Nat, +e: Dr.Ent) -> {D.Ix.list(Dr.Ix.set(es, m, e), 1n+m) == Con{e, D.Ix.list(es, m)} : Ents()}:
  %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, m, e), m), Some{e}, Ix.set.at(es, m, e)) :
    {Con{Entry(_), D.Ix.list(Dr.Ix.set(es, m, e), m)} == Con{e, D.Ix.list(es, m)} : Ents()}
  %Equal.sym(Ents(), D.Ix.list(Dr.Ix.set(es, m, e), m), D.Ix.list(es, m), list.other(es, m, e, m, Wk.le.refl(m))) :
    {Con{e, _} == Con{e, D.Ix.list(es, m)} : Ents()}
  {==}

def at.if(+es: Dr.Ix, +p: Nat, +i: Nat, s: Sigma<&2, &2, Bool, b => Tk.Spot(b, p, i)>,
  f: Lt(i, p) -> {Entry(List.get(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i))) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}) ->
  {Entry(List.get(&2, Dr.Ent, Con{Entry(Dr.Ix.get(es, p)), D.Ix.list(es, p)}, Nat.sub(p, i))) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}:
  match s:
    case (True{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(p, i), 0n, b) : {Entry(List.get(&2, Dr.Ent, Con{Entry(Dr.Ix.get(es, p)), D.Ix.list(es, p)}, _)) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}
      %Equal.sym(Nat, i, p, a) : {Entry(Dr.Ix.get(es, p)) == Entry(Dr.Ix.get(es, _)) : Dr.Ent}
      {==}
    case (False{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(p, i), 1n+Nat.sub(p, 1n+i), a) : {Entry(List.get(&2, Dr.Ent, Con{Entry(Dr.Ix.get(es, p)), D.Ix.list(es, p)}, _)) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}
      f(b)

# the entry of the name i < m, as the list has it
def list.at(+es: Dr.Ix, m: Nat, +i: Nat, h: Lt(i, m)) -> {Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}:
  match m:
    case 0n:
      Wk.lt.zero({Entry(List.get(&2, Dr.Ent, D.Ix.list(es, 0n), Nat.sub(0n, 1n+i))) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}, i, h)
    case 1n+(+p):
      at.if(es, p, i, Tk.spot(p, i, h), g => list.at(es, p, i, g))

def set.if(+es: Dr.Ix, +p: Nat, +i: Nat, +e: Dr.Ent, s: Sigma<&2, &2, Bool, b => Tk.Spot(b, p, i)>,
  f: Lt(i, p) -> {D.Ix.list(Dr.Ix.set(es, i, e), p) == List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e) : Ents()}) ->
  {D.Ix.list(Dr.Ix.set(es, i, e), 1n+p) == List.set(&2, Dr.Ent, Con{Entry(Dr.Ix.get(es, p)), D.Ix.list(es, p)}, Nat.sub(p, i), e) : Ents()}:
  match s:
    case (True{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(p, i), 0n, b) : {D.Ix.list(Dr.Ix.set(es, i, e), 1n+p) == List.set(&2, Dr.Ent, Con{Entry(Dr.Ix.get(es, p)), D.Ix.list(es, p)}, _, e) : Ents()}
      %Equal.sym(Nat, i, p, a) : {D.Ix.list(Dr.Ix.set(es, _, e), 1n+p) == Con{e, D.Ix.list(es, p)} : Ents()}
      list.push(es, p, e)
    case (False{}, (a, +b)):
      %Equal.sym(Nat, Nat.sub(p, i), 1n+Nat.sub(p, 1n+i), a) : {D.Ix.list(Dr.Ix.set(es, i, e), 1n+p) == List.set(&2, Dr.Ent, Con{Entry(Dr.Ix.get(es, p)), D.Ix.list(es, p)}, _, e) : Ents()}
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, i, e), p), Dr.Ix.get(es, p), Ix.set.other(es, i, p, e, Wk.lt.ne(i, p, b))) :
        {Con{Entry(_), D.Ix.list(Dr.Ix.set(es, i, e), p)} == Con{Entry(Dr.Ix.get(es, p)), List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e)} : Ents()}
      %Equal.sym(Ents(), D.Ix.list(Dr.Ix.set(es, i, e), p), List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e), f(b)) :
        {Con{Entry(Dr.Ix.get(es, p)), _} == Con{Entry(Dr.Ix.get(es, p)), List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e)} : Ents()}
      {==}

# a new entry for the name i < m
def list.set(+es: Dr.Ix, m: Nat, +i: Nat, +e: Dr.Ent, h: Lt(i, m)) -> {D.Ix.list(Dr.Ix.set(es, i, e), m) == List.set(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i), e) : Ents()}:
  match m:
    case 0n:
      Wk.lt.zero({D.Ix.list(Dr.Ix.set(es, i, e), 0n) == List.set(&2, Dr.Ent, D.Ix.list(es, 0n), Nat.sub(0n, 1n+i), e) : Ents()}, i, h)
    case 1n+(+p):
      set.if(es, p, i, e, Tk.spot(p, i, h), g => list.set(es, p, i, e, g))

# The table
# ---------

# the name i < m reads the entry of the list
def tab.at(+es: Dr.Ix, +m: Nat, -n: Nat, +i: Nat, +h: Lt(i, m)) -> {Dr.Tab.at(Dr.Tab{es, m, n}, i) == Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) : Dr.Ent}:
  %Equal.sym(Bool, Nat.is_lt(i, m), True{}, h) : {Entry(Dr.Ix.at(_, es, i, m)) == Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) : Dr.Ent}
  Equal.sym(Dr.Ent, Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))), Entry(Dr.Ix.get(es, i)), list.at(es, m, i, h))

# the name i < m gets the new entry
def tab.set(+es: Dr.Ix, +m: Nat, +n: Nat, +i: Nat, +e: Dr.Ent, h: Lt(i, m)) -> {Dr.Tab.set(Dr.Tab{es, m, n}, i, e) == Dr.Tab{Dr.Ix.set(es, i, e), m, n} : Dr.Tab}:
  %Equal.sym(Bool, Nat.is_lt(i, m), True{}, h) : {Dr.Tab{Dr.Ix.put(_, es, i, m, e), m, n} == Dr.Tab{Dr.Ix.set(es, i, e), m, n} : Dr.Tab}
  {==}
