# Drive: the table as the list of its entries
# ===========================================
#
# D.Ix.list(es, m) has the m entries of es, the last one first. A table that gets a name,
# or a new entry for one of its names, gives the list that the table of a list gave.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Dr
import ./den.bend as D
import ../../../Shared/proofs/tree_nat.bend as Ix
import ./tab_kit.bend as Tk
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl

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
def list.length(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat) -> {m == List.length(&2, Dr.Ent, D.Ix.list(es, m)) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, p, List.length(&2, Dr.Ent, D.Ix.list(es, p)), list.length(es, p))

# an entry at i or past it does not change the first p
def list.other(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +i: Nat, +e: Dr.Ent, p: Nat, +h: {Nat.is_le(p, i) == True{} : Bool}) -> {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), p) == D.Ix.list(es, p) : Ents()}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      %Equal.sym(Maybe<&2, Dr.Ent>, Tn.Tree.nat.get(~Dr.Ent, Tn.Tree.nat.add(~Dr.Ent, es, i, e), q), Tn.Tree.nat.get(~Dr.Ent, es, q), Ix.get.other(~Dr.Ent, es, i, q, e, gt.ne(q, i, Wk.le.lt(q, i, h)))) :
        {Con{Entry(_), D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), q)} == Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, q)), D.Ix.list(es, q)} : Ents()}
      %Equal.sym(Ents(), D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), q), D.Ix.list(es, q), list.other(es, i, e, q, Wk.lt.weak(q, i, Wk.le.lt(q, i, h)))) :
        {Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, q)), _} == Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, q)), D.Ix.list(es, q)} : Ents()}
      {==}

# a new name m
def list.push(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +e: Dr.Ent) -> {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), 1n+m) == Con{e, D.Ix.list(es, m)} : Ents()}:
  %Equal.sym(Maybe<&2, Dr.Ent>, Tn.Tree.nat.get(~Dr.Ent, Tn.Tree.nat.add(~Dr.Ent, es, m, e), m), Some{e}, Ix.get.same(~Dr.Ent, es, m, e)) :
    {Con{Entry(_), D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m)} == Con{e, D.Ix.list(es, m)} : Ents()}
  %Equal.sym(Ents(), D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m), D.Ix.list(es, m), list.other(es, m, e, m, Wk.le.refl(m))) :
    {Con{e, _} == Con{e, D.Ix.list(es, m)} : Ents()}
  {==}

def at.if(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +p: Nat, +i: Nat, s: Sigma<&2, &2, Bool, b => Tk.Spot(b, p, i)>,
  f: Lt(i, p) -> {Entry(List.get(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i))) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) : Dr.Ent}) ->
  {Entry(List.get(&2, Dr.Ent, Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), D.Ix.list(es, p)}, Nat.sub(p, i))) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) : Dr.Ent}:
  match s:
    case (True{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(p, i), 0n, b) : {Entry(List.get(&2, Dr.Ent, Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), D.Ix.list(es, p)}, _)) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) : Dr.Ent}
      %Equal.sym(Nat, i, p, a) : {Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, _)) : Dr.Ent}
      {==}
    case (False{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(p, i), 1n+Nat.sub(p, 1n+i), a) : {Entry(List.get(&2, Dr.Ent, Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), D.Ix.list(es, p)}, _)) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) : Dr.Ent}
      f(b)

# the entry of the name i < m, as the list has it
def list.at(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat, +i: Nat, h: Lt(i, m)) -> {Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) : Dr.Ent}:
  match m:
    case 0n:
      Wk.lt.zero({Entry(List.get(&2, Dr.Ent, D.Ix.list(es, 0n), Nat.sub(0n, 1n+i))) == Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) : Dr.Ent}, i, h)
    case 1n+(+p):
      at.if(es, p, i, Tk.spot(p, i, h), g => list.at(es, p, i, g))

def set.if(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +p: Nat, +i: Nat, +e: Dr.Ent, s: Sigma<&2, &2, Bool, b => Tk.Spot(b, p, i)>,
  f: Lt(i, p) -> {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), p) == List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e) : Ents()}) ->
  {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), 1n+p) == List.set(&2, Dr.Ent, Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), D.Ix.list(es, p)}, Nat.sub(p, i), e) : Ents()}:
  match s:
    case (True{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(p, i), 0n, b) : {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), 1n+p) == List.set(&2, Dr.Ent, Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), D.Ix.list(es, p)}, _, e) : Ents()}
      %Equal.sym(Nat, i, p, a) : {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, _, e), 1n+p) == Con{e, D.Ix.list(es, p)} : Ents()}
      list.push(es, p, e)
    case (False{}, (a, +b)):
      %Equal.sym(Nat, Nat.sub(p, i), 1n+Nat.sub(p, 1n+i), a) : {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), 1n+p) == List.set(&2, Dr.Ent, Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), D.Ix.list(es, p)}, _, e) : Ents()}
      %Equal.sym(Maybe<&2, Dr.Ent>, Tn.Tree.nat.get(~Dr.Ent, Tn.Tree.nat.add(~Dr.Ent, es, i, e), p), Tn.Tree.nat.get(~Dr.Ent, es, p), Ix.get.other(~Dr.Ent, es, i, p, e, Wk.lt.ne(i, p, b))) :
        {Con{Entry(_), D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), p)} == Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e)} : Ents()}
      %Equal.sym(Ents(), D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), p), List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e), f(b)) :
        {Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), _} == Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, p)), List.set(&2, Dr.Ent, D.Ix.list(es, p), Nat.sub(p, 1n+i), e)} : Ents()}
      {==}

# a new entry for the name i < m
def list.set(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat, +i: Nat, +e: Dr.Ent, h: Lt(i, m)) -> {D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), m) == List.set(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i), e) : Ents()}:
  match m:
    case 0n:
      Wk.lt.zero({D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), 0n) == List.set(&2, Dr.Ent, D.Ix.list(es, 0n), Nat.sub(0n, 1n+i), e) : Ents()}, i, h)
    case 1n+(+p):
      set.if(es, p, i, e, Tk.spot(p, i, h), g => list.set(es, p, i, e, g))

# The table
# ---------

# the name i < m reads the entry of the list
def tab.at(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, -n: Nat, +i: Nat, +h: Lt(i, m)) -> {Dr.Tab.at(Dr.Tab{es, m, n}, i) == Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) : Dr.Ent}:
  %Equal.sym(Bool, Nat.is_lt(i, m), True{}, h) : {Entry(Dr.Ix.at(_, es, i, m)) == Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) : Dr.Ent}
  Equal.sym(Dr.Ent, Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))), Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)), list.at(es, m, i, h))

# the name i < m gets the new entry
def tab.set(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +i: Nat, +e: Dr.Ent, h: Lt(i, m)) -> {Dr.Tab.set(Dr.Tab{es, m, n}, i, e) == Dr.Tab{Tn.Tree.nat.add(~Dr.Ent, es, i, e), m, n} : Dr.Tab}:
  %Equal.sym(Bool, Nat.is_lt(i, m), True{}, h) : {Dr.Tab{Dr.Ix.put(_, es, i, m, e), m, n} == Dr.Tab{Tn.Tree.nat.add(~Dr.Ent, es, i, e), m, n} : Dr.Tab}
  {==}

# Tables that agree
# -----------------

def lt.succ(+p: Nat) -> Lt(p, 1n+p):
  Wk.le.lt(p, 1n+p, Wk.le.refl(1n+p))

# the entries i < m of two tries whose lists agree
def entry.same(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}, +i: Nat, +h: Lt(i, m)) -> {Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) == Entry(Tn.Tree.nat.get(~Dr.Ent, es2, i)) : Dr.Ent}:
  Equal.trans(Dr.Ent, Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)), Entry(List.get(&2, Dr.Ent, D.Ix.list(es2, m), Nat.sub(m, 1n+i))), Entry(Tn.Tree.nat.get(~Dr.Ent, es2, i)),
    (%e : {Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)) == Entry(List.get(&2, Dr.Ent, _, Nat.sub(m, 1n+i))) : Dr.Ent}; Equal.sym(Dr.Ent, Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))), Entry(Tn.Tree.nat.get(~Dr.Ent, es, i)), list.at(es, m, i, h))),
    list.at(es2, m, i, h))

def at.same.if(b: Bool, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat, -n: Nat, -n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}, +i: Nat, +eb: {Nat.is_lt(i, m) == b : Bool}) ->
  {Dr.Tab.at(Dr.Tab{es, m, n}, i) == Dr.Tab.at(Dr.Tab{es2, m, n2}, i) : Dr.Ent}:
  match b m:
    case True{} +m:
      %Equal.sym(Bool, Nat.is_lt(i, m), True{}, eb) : {Entry(Dr.Ix.at(_, es, i, m)) == Entry(Dr.Ix.at(_, es2, i, m)) : Dr.Ent}
      entry.same(es, es2, m, e, i, eb)
    case False{} 0n:
      %Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, eb) : {Entry(Dr.Ix.at(_, es, i, 0n)) == Entry(Dr.Ix.at(_, es2, i, 0n)) : Dr.Ent}
      {==}
    case False{} 1n+(+p):
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, eb) : {Entry(Dr.Ix.at(_, es, i, 1n+p)) == Entry(Dr.Ix.at(_, es2, i, 1n+p)) : Dr.Ent}
      entry.same(es, es2, 1n+p, e, p, lt.succ(p))

# what two tables of the same m names read
def at.same(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, -n: Nat, -n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}, +i: Nat) -> {Dr.Tab.at(Dr.Tab{es, m, n}, i) == Dr.Tab.at(Dr.Tab{es2, m, n2}, i) : Dr.Ent}:
  at.same.if(Nat.is_lt(i, m), es, es2, m, n, n2, e, i, {==})

def look.same(s: Dr.Sym, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, -n: Nat, -n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}) -> {Dr.Tab.look(Dr.Tab{es, m, n}, s) == Dr.Tab.look(Dr.Tab{es2, m, n2}, s) : Dr.Look}:
  match s:
    case Dr.Sym.nam{+i}:
      Equal.cong(Dr.Ent, Dr.Look, z => Dr.Look.of(i, z), Dr.Tab.at(Dr.Tab{es, m, n}, i), Dr.Tab.at(Dr.Tab{es2, m, n2}, i), at.same(es, es2, m, n, n2, e, i))
    case Dr.Sym.imm{_}:
      {==}
    case Dr.Sym.con{_, _}:
      {==}

def ctor.same(s: Nt.Special, as: List<&2, Dr.Sym>, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}) ->
  {Dr.Ctor.sort(s, as, Dr.Tab{es, m, n}) == Dr.Ctor.sort(s, as, Dr.Tab{es2, m, n2}) : Dr.Sort}:
  match s as:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      Equal.cong(Dr.Look, Dr.Sort, l => Dr.Ctor.sort.succ(l), Dr.Tab.look(Dr.Tab{es, m, n}, p), Dr.Tab.look(Dr.Tab{es2, m, n2}, p), look.same(p, es, es2, m, n, n2, e))
    case Nt.Special.u32{} Con{+p, Nil{}}:
      Equal.cong(Dr.Look, Dr.Sort, l => Dr.Ctor.sort.u32(Dr.Look.sort(l)), Dr.Tab.look(Dr.Tab{es, m, n}, p), Dr.Tab.look(Dr.Tab{es2, m, n2}, p), look.same(p, es, es2, m, n, n2, e))
    case Nt.Special.wcon{} Con{+b, Con{+p, Nil{}}}:
      %look.same(b, es, es2, m, n, n2, e) : {Dr.Ctor.sort.word(Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b)), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p))) == Dr.Ctor.sort.word(Dr.Look.is_bool(_), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es2, m, n2}, p))) : Dr.Sort}
      %look.same(p, es, es2, m, n, n2, e) : {Dr.Ctor.sort.word(Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b)), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p))) == Dr.Ctor.sort.word(Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b)), Dr.Look.sort(_)) : Dr.Sort}
      {==}
    case Nt.Special.succ{} Nil{}:
      {==}
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.u32{} Nil{}:
      {==}
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.wcon{} Nil{}:
      {==}
    case Nt.Special.wcon{} Con{_, Nil{}}:
      {==}
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      {==}
    case Nt.Special.zero{} _:
      {==}
    case Nt.Special.wnil{} _:
      {==}
    case Nt.Special.none{} _:
      {==}

# the sort of a node does not look past the m names, nor at how many values there are
def sort.same(nd: Dr.Node, so: Dr.Sort, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}) ->
  {Dr.Node.sort(nd, so, Dr.Tab{es, m, n}) == Dr.Node.sort(nd, so, Dr.Tab{es2, m, n2}) : Dr.Sort}:
  match nd so:
    case Dr.Node.ctor{+k, +as} Dr.Sort.any{}:
      ctor.same(Nt.Special.of(k), as, es, es2, m, n, n2, e)
    case Dr.Node.ctor{+k, +as} Dr.Sort.free{}:
      ctor.same(Nt.Special.of(k), as, es, es2, m, n, n2, e)
    case Dr.Node.ctor{+k, +as} Dr.Sort.data{}:
      ctor.same(Nt.Special.of(k), as, es, es2, m, n, n2, e)
    case Dr.Node.ctor{+k, +as} Dr.Sort.num{_}:
      ctor.same(Nt.Special.of(k), as, es, es2, m, n, n2, e)
    case Dr.Node.any{} Dr.Sort.any{}:
      {==}
    case Dr.Node.any{} Dr.Sort.free{}:
      {==}
    case Dr.Node.any{} Dr.Sort.data{}:
      {==}
    case Dr.Node.any{} Dr.Sort.num{_}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.row{_} Dr.Sort.any{}:
      {==}
    case Dr.Node.row{_} Dr.Sort.free{}:
      {==}
    case Dr.Node.row{_} Dr.Sort.data{}:
      {==}
    case Dr.Node.row{_} Dr.Sort.num{_}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.any{}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.free{}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.data{}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.num{_}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.open{_} Dr.Sort.any{}:
      {==}
    case Dr.Node.open{_} Dr.Sort.free{}:
      {==}
    case Dr.Node.open{_} Dr.Sort.data{}:
      {==}
    case Dr.Node.open{_} Dr.Sort.num{_}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.num{_}:
      {==}

# Tries that agree
# ----------------

# es and es2 have the same entries below p
def Agree(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, p: Nat) -> Data:
  match p:
    case 0n:
      Unit
    case 1n+(+q):
      Sigma<&2, &2, {Tn.Tree.nat.get(~Dr.Ent, es, q) == Tn.Tree.nat.get(~Dr.Ent, es2, q) : Maybe<&2, Dr.Ent>}, _ => Agree(es, es2, q)>

def list.agree(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, p: Nat, g: Agree(es, es2, p)) -> {D.Ix.list(es, p) == D.Ix.list(es2, p) : Ents()}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      (a, g2) = g
      %a : {Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, q)), D.Ix.list(es, q)} == Con{Entry(_), D.Ix.list(es2, q)} : Ents()}
      %list.agree(es, es2, q, g2) : {Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, q)), D.Ix.list(es, q)} == Con{Entry(Tn.Tree.nat.get(~Dr.Ent, es, q)), _} : Ents()}
      {==}

# an entry at i or past it leaves the ones below p
def agree.set(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +i: Nat, +e: Dr.Ent, p: Nat, +h: {Nat.is_le(p, i) == True{} : Bool}) -> Agree(Tn.Tree.nat.add(~Dr.Ent, es, i, e), es, p):
  match p:
    case 0n:
      Unit{}
    case 1n+(+q):
      (Ix.get.other(~Dr.Ent, es, i, q, e, gt.ne(q, i, Wk.le.lt(q, i, h))), agree.set(es, i, e, q, Wk.lt.weak(q, i, Wk.le.lt(q, i, h))))

def right.at(e: Maybe<&2, Dr.Ent>, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, +q: Nat, +n: Nat, +el: {D.Ix.list(es, q) == D.Ix.list(es2, q) : Ents()}, -k1: Nat -> Bool, -k2: Nat -> Bool, ih: @+j: Nat -> {k1(j) == k2(j) : Bool}) ->
  {D.Ent.right(e, es, q, n, k1) == D.Ent.right(e, es2, q, n, k2) : Bool}:
  match e:
    case Some{Dr.Ent{Some{Fl.Atom.loc{+j}}, Dr.Node.any{}, _, None{}}}:
      Equal.cong(Bool, Bool, z => Bool.and(Nat.is_eq(n, 1n+j), z), k1(j), k2(j), ih(j))
    case Some{Dr.Ent{None{}, +nd, +so, None{}}}:
      %sort.same(nd, so, es, es2, q, n, n, el) : {Bool.and(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, q, n})), k1(n)) == Bool.and(Dr.Sort.is_eq(so, _), k2(n)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, q, n})), z), k1(n), k2(n), ih(n))
    case None{}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.any{}, _, Some{_}}}:
      {==}
    case Some{Dr.Ent{None{}, _, _, Some{_}}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tup{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.row{_}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.ctor{_, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.norm{_}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.view{_, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.two{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.fun{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pap{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.exp{_, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.part{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.rest{_, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tail{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.open{_}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.prim{_, _, _}, _, _}}:
      {==}
    case Some{Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pick{_, _, _, _, _}, _, _}}:
      {==}

# whether a table is right does not look past its names
def right.agree(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +es2: Tr.Tree<Maybe<&2, Dr.Ent>>, p: Nat, +n: Nat, +g: Agree(es, es2, p)) -> {D.Ents.are_right(es, p, n) == D.Ents.are_right(es2, p, n) : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      (+a, +g2) = g
      %a : {D.Ent.right(Tn.Tree.nat.get(~Dr.Ent, es, q), es, q, n, j => D.Ents.are_right(es, q, j)) == D.Ent.right(_, es2, q, n, j => D.Ents.are_right(es2, q, j)) : Bool}
      right.at(Tn.Tree.nat.get(~Dr.Ent, es, q), es, es2, q, n, list.agree(es, es2, q, g2), j => D.Ents.are_right(es, q, j), j => D.Ents.are_right(es2, q, j), +j => right.agree(es, es2, q, j, g2))

# the names of the values from lo to hi do not look past the m entries
def first.agree(-es: Tr.Tree<Maybe<&2, Dr.Ent>>, -es2: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat, -lo: Nat, -hi: Nat, +g: Agree(es, es2, m)) -> {Dr.Ents.first.go(m, es, lo, hi) == Dr.Ents.first.go(m, es2, lo, hi) : List<&2, Dr.Sym>}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      (a, g2) = g
      %a : {Dr.First.con(Dr.Ent.place.of(Tn.Tree.nat.get(~Dr.Ent, es, q)), q, lo, hi, Dr.Ents.first.go(q, es, lo, hi)) == Dr.First.con(Dr.Ent.place.of(_), q, lo, hi, Dr.Ents.first.go(q, es2, lo, hi)) : List<&2, Dr.Sym>}
      %first.agree(es, es2, q, lo, hi, g2) : {Dr.First.con(Dr.Ent.place.of(Tn.Tree.nat.get(~Dr.Ent, es, q)), q, lo, hi, Dr.Ents.first.go(q, es, lo, hi)) == Dr.First.con(Dr.Ent.place.of(Tn.Tree.nat.get(~Dr.Ent, es, q)), q, lo, hi, _) : List<&2, Dr.Sym>}
      {==}
