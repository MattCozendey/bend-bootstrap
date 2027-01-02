# Drive: the table as the list of its entries
# ===========================================
#
# D.Ix.list(es, m) has the m entries of es, the last one first. A table that gets a name,
# or a new entry for one of its names, gives the list that the table of a list gave.

import Base
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Dr
import ./den.bend as D
import ./tab_ix.bend as Ix
import ./tab_kit.bend as Tk
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/arith.bend as A

def Ents() -> Type:
  List<&2, Dr.Ent>

def Lt(-a: Nat, -b: Nat) -> Data:
  Wk.Yes(Nat.is_lt(a, b))

def Entry(m: Maybe<&2, Dr.Ent>) -> Dr.Ent:
  Maybe.default(&2, Dr.Ent, m, Dr.Ent.none())

def gt.ne(q: Nat, i: Nat, h: Lt(q, i)) -> Wk.No(Nat.is_eq(i, q)):
  match q i:
    case 0n 0n:
      Wk.lt.zero(Wk.No(Nat.is_eq(0n, 0n)), 0n, h)
    case 0n 1n+_:
      {==}
    case 1n+(+q1) 0n:
      Wk.lt.zero(Wk.No(Nat.is_eq(0n, 1n+q1)), 1n+q1, h)
    case 1n+(+q1) 1n+(+i1):
      gt.ne(q1, i1, h)

# the list has the m entries
def list.length(+es: Dr.Ix, m: Nat) -> {m == D.length.of2(es, m) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      %list.length(es, p) : {1n+p == 1n+_ : Nat}
      {==}

# an entry at i or past it does not change the first p
def list.other(+es: Dr.Ix, +i: Nat, -e: Dr.Ent, p: Nat, +h: Wk.Yes(Nat.is_le(p, i))) -> {D.Ix.list(Dr.Ix.set(es, i, e), p) == D.Ix.list(es, p) : Ents()}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      -t1 = Dr.Ix.get(es, q)
      %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, i, e), q), t1, Ix.set.other(es, i, q, e, gt.ne(q, i, Wk.le.lt(q, i, h)))) :
        {Con{Entry(_), D.Ix.list(Dr.Ix.set(es, i, e), q)} == Con{Entry(t1), D.Ix.list(es, q)} : Ents()}
      %Equal.sym(Ents(), D.Ix.list(Dr.Ix.set(es, i, e), q), D.Ix.list(es, q), list.other(es, i, e, q, Wk.lt.weak(q, i, Wk.le.lt(q, i, h)))) :
        {Con{Entry(t1), _} == Con{Entry(t1), D.Ix.list(es, q)} : Ents()}
      {==}

# a new name m
def list.push(+es: Dr.Ix, +m: Nat, -e: Dr.Ent) -> {D.Ix.list(Dr.Ix.set(es, m, e), 1n+m) == Con{e, D.Ix.list(es, m)} : Ents()}:
  %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(Dr.Ix.set(es, m, e), m), Some{e}, Ix.set.at(es, m, e)) :
    {Con{Entry(_), D.Ix.list(Dr.Ix.set(es, m, e), m)} == Con{e, D.Ix.list(es, m)} : Ents()}
  %Equal.sym(Ents(), D.Ix.list(Dr.Ix.set(es, m, e), m), D.Ix.list(es, m), list.other(es, m, e, m, Wk.le.refl(m))) :
    {Con{e, _} == Con{e, D.Ix.list(es, m)} : Ents()}
  {==}

# the entry of the name i < m, as the list has it
def list.at(+es: Dr.Ix, m: Nat, +i: Nat, h: Lt(i, m)) -> {Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}:
  match m:
    case 0n:
      Wk.lt.zero({Entry(List.get(&2, Dr.Ent, D.Ix.list(es, 0n), Nat.sub(0n, 1n+i))) == Entry(Dr.Ix.get(es, i)) : Dr.Ent}, i, h)
    case 1n+(+p):
      -t2 = Entry(Dr.Ix.get(es, i))
      -t1 = Entry(Dr.Ix.get(es, p))
      {\{Tuple: \{True: \{Tuple: a => b => (%Equal.sym(Nat, Nat.sub(p, i), 0n, b) : {Entry(List.get(&2, Dr.Ent, Con{t1, D.Ix.list(es, p)}, _)) == t2 : Dr.Ent}; %Equal.sym(Nat, i, p, a) : {t1 == Entry(Dr.Ix.get(es, _)) : Dr.Ent}; {==}); \{}}; \{False: \{Tuple: a => b => (%Equal.sym(Nat, Nat.sub(p, i), 1n+Nat.sub(p, 1n+i), a) : {Entry(List.get(&2, Dr.Ent, Con{t1, D.Ix.list(es, p)}, _)) == t2 : Dr.Ent}; list.at(es, p, i, b)); \{}}; \{}}}; \{}} : @s2: Sigma<&2, &2, Bool, b2 => Tk.Spot(b2, p, i)> -> {Entry(List.get(&2, Dr.Ent, Con{t1, D.Ix.list(es, p)}, Nat.sub(p, i))) == t2 : Dr.Ent}}(Tk.spot(p, i, h))

# a new entry for the name i < m
def list.set(+es: Dr.Ix, m: Nat, +i: Nat, -e: Dr.Ent, h: Lt(i, m)) -> {D.Ix.list(Dr.Ix.set(es, i, e), m) == List.set(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i), e) : Ents()}:
  match m:
    case 0n:
      Wk.lt.zero({D.Ix.list(Dr.Ix.set(es, i, e), 0n) == List.set(&2, Dr.Ent, D.Ix.list(es, 0n), Nat.sub(0n, 1n+i), e) : Ents()}, i, h)
    case 1n+(+p):
      -t4 = D.Ix.list(es, p)
      -t3 = Dr.Ix.set(es, i, e)
      -t2 = Entry(Dr.Ix.get(es, p))
      -t1 = List.set(&2, Dr.Ent, t4, Nat.sub(p, 1n+i), e)
      {\{Tuple: \{True: \{Tuple: a => b => (%Equal.sym(Nat, Nat.sub(p, i), 0n, b) : {D.Ix.list(t3, 1n+p) == List.set(&2, Dr.Ent, Con{t2, t4}, _, e) : Ents()}; %Equal.sym(Nat, i, p, a) : {D.Ix.list(Dr.Ix.set(es, _, e), 1n+p) == Con{e, t4} : Ents()}; list.push(es, p, e)); \{}}; \{False: \{Tuple: a => +b => (%Equal.sym(Nat, Nat.sub(p, i), 1n+Nat.sub(p, 1n+i), a) : {D.Ix.list(t3, 1n+p) == List.set(&2, Dr.Ent, Con{t2, t4}, _, e) : Ents()}; %Equal.sym(Maybe<&2, Dr.Ent>, Dr.Ix.get(t3, p), Dr.Ix.get(es, p), Ix.set.other(es, i, p, e, Wk.lt.ne(i, p, b))) : {Con{Entry(_), D.Ix.list(t3, p)} == Con{t2, t1} : Ents()}; %Equal.sym(Ents(), D.Ix.list(t3, p), t1, list.set(es, p, i, e, b)) : {Con{t2, _} == Con{t2, t1} : Ents()}; {==}); \{}}; \{}}}; \{}} : @s2: Sigma<&2, &2, Bool, b2 => Tk.Spot(b2, p, i)> -> {D.Ix.list(t3, 1n+p) == List.set(&2, Dr.Ent, Con{t2, t4}, Nat.sub(p, i), e) : Ents()}}(Tk.spot(p, i, h))
# The table
# ---------


# Tables that agree
# -----------------

# the entries i < m of two tries whose lists agree
def entry.same(+es: Dr.Ix, +es2: Dr.Ix, +m: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}, +i: Nat, +h: Lt(i, m)) -> {Entry(Dr.Ix.get(es, i)) == Entry(Dr.Ix.get(es2, i)) : Dr.Ent}:
  -t1 = Entry(Dr.Ix.get(es, i))
  %list.at(es2, m, i, h) : {t1 == _ : Dr.Ent}
  (%e : {t1 == Entry(List.get(&2, Dr.Ent, _, Nat.sub(m, 1n+i))) : Dr.Ent}; Equal.sym(Dr.Ent, Entry(List.get(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i))), t1, list.at(es, m, i, h)))

def look.same(s: Dr.Sym, +es: Dr.Ix, +es2: Dr.Ix, +m: Nat, -n: Nat, -n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}) -> {Dr.Tab.look(Dr.Tab{es, m, n}, s) == Dr.Tab.look(Dr.Tab{es2, m, n2}, s) : Dr.Look}:
  match s:
    case Dr.Sym.nam{+i}:
      Equal.cong(Dr.Ent, Dr.Look, z => Dr.Look.of(i, z), Dr.Tab.at(Dr.Tab{es, m, n}, i), Dr.Tab.at(Dr.Tab{es2, m, n2}, i), {\{True: +m2 => e2 => +eb2 => (%Equal.sym(Bool, Nat.is_lt(i, m2), True{}, eb2) : {Entry(Dr.Ix.at(_, es, i, m2)) == Entry(Dr.Ix.at(_, es2, i, m2)) : Dr.Ent}; entry.same(es, es2, m2, e2, i, eb2)); \{False: \{Zero: e2 => eb2 => (%Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, eb2) : {Entry(Dr.Ix.at(_, es, i, 0n)) == Entry(Dr.Ix.at(_, es2, i, 0n)) : Dr.Ent}; {==}); \{Succ: +p => e2 => eb2 => (%Equal.sym(Bool, Nat.is_lt(i, 1n+p), False{}, eb2) : {Entry(Dr.Ix.at(_, es, i, 1n+p)) == Entry(Dr.Ix.at(_, es2, i, 1n+p)) : Dr.Ent}; entry.same(es, es2, 1n+p, e2, p, A.lt.next(p))); \{}}}; \{}}} : @b2: Bool -> @m3: Nat -> @+e2: {D.Ix.list(es, m3) == D.Ix.list(es2, m3) : Ents()} -> @+eb2: {Nat.is_lt(i, m3) == b2 : Bool} -> {Dr.Tab.at(Dr.Tab{es, m3, n}, i) == Dr.Tab.at(Dr.Tab{es2, m3, n2}, i) : Dr.Ent}}(Nat.is_lt(i, m), m, e, {==}))
    case Dr.Sym.imm{_}:
      {==}
    case Dr.Sym.con{_, _}:
      {==}

def ctor.same(s: Nt.Special, as: List<&2, Dr.Sym>, +es: Dr.Ix, +es2: Dr.Ix, +m: Nat, +n: Nat, +n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}) ->
  {Dr.Ctor.sort(s, as, Dr.Tab{es, m, n}) == Dr.Ctor.sort(s, as, Dr.Tab{es2, m, n2}) : Dr.Sort}:
  match s as:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      %look.same(p, es, es2, m, n, n2, e) : {Dr.Ctor.sort.succ(Dr.Tab.look(Dr.Tab{es, m, n}, p)) == Dr.Ctor.sort.succ(_) : Dr.Sort}
      {==}
    case Nt.Special.u32{} Con{+p, Nil{}}:
      %look.same(p, es, es2, m, n, n2, e) : {Dr.Ctor.sort.u32(Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p))) == Dr.Ctor.sort.u32(Dr.Look.sort(_)) : Dr.Sort}
      {==}
    case Nt.Special.wcon{} Con{+b, Con{+p, Nil{}}}:
      -t2 = Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b))
      -t1 = Dr.Ctor.sort.word(t2, Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p)))
      %look.same(b, es, es2, m, n, n2, e) : {t1 == Dr.Ctor.sort.word(Dr.Look.is_bool(_), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es2, m, n2}, p))) : Dr.Sort}
      %look.same(p, es, es2, m, n, n2, e) : {t1 == Dr.Ctor.sort.word(t2, Dr.Look.sort(_)) : Dr.Sort}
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
def sort.same(nd: Dr.Node, so: Dr.Sort, +es: Dr.Ix, +es2: Dr.Ix, +m: Nat, +n: Nat, +n2: Nat, +e: {D.Ix.list(es, m) == D.Ix.list(es2, m) : Ents()}) ->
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
def Agree(+es: Dr.Ix, +es2: Dr.Ix, p: Nat) -> Data:
  match p:
    case 0n:
      Unit
    case 1n+(+q):
      Sigma<&2, &2, {Dr.Ix.get(es, q) == Dr.Ix.get(es2, q) : Maybe<&2, Dr.Ent>}, _ => Agree(es, es2, q)>

def list.agree(+es: Dr.Ix, +es2: Dr.Ix, p: Nat, g: Agree(es, es2, p)) -> {D.Ix.list(es, p) == D.Ix.list(es2, p) : Ents()}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      (a, g2) = g
      -t1 = Entry(Dr.Ix.get(es, q))
      %a : {Con{t1, D.Ix.list(es, q)} == Con{Entry(_), D.Ix.list(es2, q)} : Ents()}
      %list.agree(es, es2, q, g2) : {Con{t1, D.Ix.list(es, q)} == Con{t1, _} : Ents()}
      {==}

# an entry at i or past it leaves the ones below p
def agree.set(+es: Dr.Ix, +i: Nat, -e: Dr.Ent, p: Nat, +h: Wk.Yes(Nat.is_le(p, i))) -> Agree(Dr.Ix.set(es, i, e), es, p):
  match p:
    case 0n:
      Unit{}
    case 1n+(+q):
      (Ix.set.other(es, i, q, e, gt.ne(q, i, Wk.le.lt(q, i, h))), agree.set(es, i, e, q, Wk.lt.weak(q, i, Wk.le.lt(q, i, h))))

def right.at(e: Maybe<&2, Dr.Ent>, +es: Dr.Ix, +es2: Dr.Ix, +q: Nat, +n: Nat, +el: {D.Ix.list(es, q) == D.Ix.list(es2, q) : Ents()}, -k1: Nat -> Bool, -k2: Nat -> Bool, ih: @+j: Nat -> {k1(j) == k2(j) : Bool}) ->
  {D.Ent.right(e, es, q, n, k1) == D.Ent.right(e, es2, q, n, k2) : Bool}:
  match e:
    case Some{Dr.Ent{Some{Fl.Atom.loc{+j}}, Dr.Node.any{}, _, None{}}}:
      Equal.cong(Bool, Bool, z => Bool.and(Nat.is_eq(n, 1n+j), z), k1(j), k2(j), ih(j))
    case Some{Dr.Ent{None{}, +nd, +so, None{}}}:
      -t1 = Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, q, n}))
      %sort.same(nd, so, es, es2, q, n, n, el) : {Bool.and(t1, k1(n)) == Bool.and(Dr.Sort.is_eq(so, _), k2(n)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(t1, z), k1(n), k2(n), ih(n))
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
def right.agree(+es: Dr.Ix, +es2: Dr.Ix, p: Nat, +n: Nat, +g: Agree(es, es2, p)) -> {D.Ents.are_right(es, p, n) == D.Ents.are_right(es2, p, n) : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      (+a, +g2) = g
      %a : {D.Ent.right(Dr.Ix.get(es, q), es, q, n, j => D.Ents.are_right(es, q, j)) == D.Ent.right(_, es2, q, n, j => D.Ents.are_right(es2, q, j)) : Bool}
      right.at(Dr.Ix.get(es, q), es, es2, q, n, list.agree(es, es2, q, g2), j => D.Ents.are_right(es, q, j), j => D.Ents.are_right(es2, q, j), j => right.agree(es, es2, q, j, g2))

# the names of the values from lo to hi do not look past the m entries
def first.agree(-es: Dr.Ix, -es2: Dr.Ix, m: Nat, -lo: Nat, -hi: Nat, +g: Agree(es, es2, m)) -> {Dr.Ents.first.go(m, es, lo, hi) == Dr.Ents.first.go(m, es2, lo, hi) : List<&2, Dr.Sym>}:
  match m:
    case 0n:
      {==}
    case 1n+(+q):
      (a, g2) = g
      -t1 = Dr.First.con(Dr.Ent.place.of(Dr.Ix.get(es, q)), q, lo, hi, Dr.Ents.first.go(q, es, lo, hi))
      %a : {t1 == Dr.First.con(Dr.Ent.place.of(_), q, lo, hi, Dr.Ents.first.go(q, es2, lo, hi)) : List<&2, Dr.Sym>}
      %first.agree(es, es2, q, lo, hi, g2) : {t1 == Dr.First.con(Dr.Ent.place.of(Dr.Ix.get(es, q)), q, lo, hi, _) : List<&2, Dr.Sym>}
      {==}
