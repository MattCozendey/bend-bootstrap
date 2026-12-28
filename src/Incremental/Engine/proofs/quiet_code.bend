# The host: the code of a home that stays
# =======================================
#
# The code of a home that does not go out has the same bytes after the turn: each number in
# it is that of a function that has not moved, or of a label with the same number.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Emit/impl.bend as Em
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Compiler/Wasm/Link/proofs/num_labels.bend as L
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Compiler/Wasm/shared/bytes.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../impl.bend as En
import ./sets.bend as St
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_homes.bend as Th
import ./one_tries.bend as Tr
import ./one_numbers.bend as One
import ./all_labels.bend as Al
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ./quiet_out.bend as Q
import ./quiet_num.bend as Qn
import ./quiet_label.bend as Ql
import ./quiet_place.bend as P
# the proofs of the laws that are used here
import ./all_laws.bend as Lw

def Name() -> Data:
  List<&2, Word(8n)>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The rows of an object
# ---------------------

# the table of the side s
def Tab(s: Nt.Side, o: Ob.Obj) -> P.Table():
  match s o:
    case Nt.Side.call{} Ob.Obj{_, _, _, Ob.Tables{_, cs, _, _}}:
      cs
    case Nt.Side.value{} Ob.Obj{_, _, _, Ob.Tables{_, _, vs, _}}:
      vs
    case Nt.Side.tree{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, ts}}:
      ts

def Mems(+s: Nt.Side, +l: Lk.Linked) -> Nm.Trie<Lk.Member>:
  Lk.Homes.side(Lk.Member, s, Lk.Linked.members(l))

def rows.side(s: Nt.Side, o: Ob.Obj, l: Lk.Linked) -> {Ob.Rows.side(s, Lk.Linked.rows(o, l)) == Lk.Table.fns(Tab(s, o), Mems(s, l)) : Ob.Row<Ob.Fns>}:
  match s o l:
    case Nt.Side.call{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Lk.Homes{_, _, _}, _, _, _}:
      {==}
    case Nt.Side.value{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Lk.Homes{_, _, _}, _, _, _}:
      {==}
    case Nt.Side.tree{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}} Lk.Linked{_, Lk.Homes{_, _, _}, _, _, _}:
      {==}

# the number that the linker writes for the function w at the place p
def fn.is(+s: Nt.Side, +p: Ob.Place, +w: Nat, +o: Ob.Obj, +l: Lk.Linked) -> {Ob.Rows.fn(s, p, w, Lk.Linked.rows(o, l)) == Ob.Fns.at(P.Fns.of(P.At(p, Tab(s, o)), Mems(s, l)), w) : U32}:
  %P.row.fns(p, Tab(s, o), Mems(s, l)) : {Ob.Rows.fn(s, p, w, Lk.Linked.rows(o, l)) == Ob.Fns.at(_, w) : U32}
  %rows.side(s, o, l) : {Ob.Rows.fn(s, p, w, Lk.Linked.rows(o, l)) == Ob.Fns.at(Ob.Row.at(Ob.Fns, p, _, Ob.Fns.none{}), w) : U32}
  {==}

# and for the label there
def kind.is(+p: Ob.Place, o: Ob.Obj, l: Lk.Linked) -> {Ob.Rows.kind(p, Lk.Linked.rows(o, l)) == P.Kind.of(P.At(p, Lk.Obj.labels(o)), Lk.Linked.labels(l)) : U32}:
  match o l:
    case Ob.Obj{_, _, _, Ob.Tables{+tl, _, _, _}} Lk.Linked{_, Lk.Homes{_, _, _}, +ls, _, _}:
      P.row.kinds(p, tl, ls)

# the member of a home, by the hash of its name
def mem.is(s: Nt.Side, +k: Name(), ms: Me.Members()) -> {Nm.Trie.find(Lk.Member, Lk.Homes.side(Lk.Member, s, ms), Nm.Name.hash(k), Nm.Name.hash(k), k) == Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, ms) : Maybe<&2, Lk.Member>}:
  match s ms:
    case Nt.Side.call{} Lk.Homes{+cs, _, _}:
      Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.get(Lk.Member, k, cs), Nm.Trie.find(Lk.Member, cs, Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(Lk.Member, k, cs))
    case Nt.Side.value{} Lk.Homes{_, +vs, _}:
      Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.get(Lk.Member, k, vs), Nm.Trie.find(Lk.Member, vs, Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(Lk.Member, k, vs))
    case Nt.Side.tree{} Lk.Homes{_, _, +ts}:
      Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.get(Lk.Member, k, ts), Nm.Trie.find(Lk.Member, ts, Nm.Name.hash(k), Nm.Name.hash(k), k), Np.get.find(Lk.Member, k, ts))

# Hidden functions
# ----------------

# m: the way to the own name k of the home
def own.way(m: Maybe<&2, Ob.Place>, +cs: P.Table(), +k: Name(), +nm: Name(), +p: Ob.Place, +hh: U32, +b: Nat, em: {Lk.Table.way(cs, Nm.Name.hash(k), Nm.Name.hash(k), k) == m : Maybe<&2, Ob.Place>}, +at: {P.At(p, cs) == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>}, may: Yes(Lk.Place.may(Nt.Side.call{}, 1n+b, p, m))) ->
  {nm == k : Name()}:
  match m:
    case None{}:
      K.ff({nm == k : Name()}, may)
    case Some{+r}:
      Equal.cong(Maybe<&2, P.Spot>, Name(), x => P.Spot.name(x), Some{P.Spot{hh, nm}}, Some{P.Spot{Nm.Name.hash(k), k}},
        Equal.trans(Maybe<&2, P.Spot>, Some{P.Spot{hh, nm}}, P.At(p, cs), Some{P.Spot{Nm.Name.hash(k), k}}, Equal.sym(Maybe<&2, P.Spot>, P.At(p, cs), Some{P.Spot{hh, nm}}, at),
          (%Equal.sym(Ob.Place, p, r, P.place.eq(p, r, may)) : {P.At(_, cs) == Some{P.Spot{Nm.Name.hash(k), k}} : Maybe<&2, P.Spot>}; P.way.at(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, r, em))))

def own.home(-nm: Name(), +k: Name(), e: {nm == k : Name()}) -> Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, nm}, Nt.Home.def{Nt.Side.call{}, k})):
  %Equal.sym(Name(), nm, k, e) : Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, _}, Nt.Home.def{Nt.Side.call{}, k}))
  Q.self.is(Nt.Home.def{Nt.Side.call{}, k})

# a home that may name the hidden function of a home is this home
def own.side(s: Nt.Side, o: Ob.Obj, +k: Name(), +nm: Name(), +p: Ob.Place, +hh: U32, +b: Nat, +at: {P.At(p, Tab(Nt.Side.call{}, o)) == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>}, may: Yes(Lk.Place.may(Nt.Side.call{}, 1n+b, p, Lk.Home.place(Nt.Home.def{s, k}, Lk.Obj.tables(o))))) ->
  Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, nm}, Nt.Home.def{s, k})):
  match s o:
    case Nt.Side.call{} Ob.Obj{_, _, _, Ob.Tables{_, +cs, _, _}}:
      own.home(nm, k, own.way(Lk.Table.way(cs, Nm.Name.hash(k), Nm.Name.hash(k), k), cs, k, nm, p, hh, b, {==}, at, may))
    case Nt.Side.value{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      K.ff(Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, nm}, Nt.Home.def{Nt.Side.value{}, k})), may)
    case Nt.Side.tree{} Ob.Obj{_, _, _, Ob.Tables{_, _, _, _}}:
      K.ff(Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, nm}, Nt.Home.def{Nt.Side.tree{}, k})), may)

def u32.self(+x: U32) -> Yes(U32.is_eq(x, x)):
  Np.u32.refl(x)

# the function w of the code is the function v, which has the same key and fits
def own.at(s2: Nt.Side, v: Nat, w: Nat, +o: Ob.Obj, +s: Nt.Side, +k: Name(), +nm: Name(), +p: Ob.Place, +hh: U32, key: {One.Key(v) == One.Key(w) : U32}, low: Ol.Fits(v), at: {P.At(p, Tab(s2, o)) == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>}, hd: Yes(Lk.Home.hides(Nt.Home.def{s2, nm}, v)),
  may: Yes(Lk.Place.may(s2, w, p, Lk.Home.place(Nt.Home.def{s, k}, Lk.Obj.tables(o))))) -> Yes(En.Home.is_eq(Nt.Home.def{s2, nm}, Nt.Home.def{s, k})):
  match s2 v w:
    case Nt.Side.call{} 0n _:
      K.ff(Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, nm}, Nt.Home.def{s, k})), hd)
    case Nt.Side.call{} 1n++a 0n:
      K.zero.succ(Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.call{}, nm}, Nt.Home.def{s, k})), a, Equal.sym(Nat, 1n+a, 0n, Me.key.inj(1n+a, 0n, low, {==}, (%key : Yes(U32.is_eq(One.Key(1n+a), _)); u32.self(One.Key(1n+a))))))
    case Nt.Side.call{} 1n++a 1n++b:
      own.side(s, o, k, nm, p, hh, b, at, may)
    case Nt.Side.value{} _ _:
      K.ff(Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.value{}, nm}, Nt.Home.def{s, k})), hd)
    case Nt.Side.tree{} _ _:
      K.ff(Yes(En.Home.is_eq(Nt.Home.def{Nt.Side.tree{}, nm}, Nt.Home.def{s, k})), hd)

# Numbers by their keys
# ---------------------

def keyed.at(+f: Ob.Fns, +g: Ob.Fns, +x: U32, +w: Nat, s: One.Small(x), +ex: {x == One.Key(w) : U32}, h: @+v: Nat -> {Nu.fits(32n, 1n+v) == True{} : Bool} -> {One.Key(v) == One.Key(w) : U32} -> {Ob.Fns.at(f, v) == Ob.Fns.at(g, v) : U32}) -> {Ob.Fns.go(f, x) == Ob.Fns.go(g, x) : U32}:
  match s:
    case Inl{e}:
      %Equal.sym(U32, x, 0, e) : {Ob.Fns.go(f, _) == Ob.Fns.go(g, _) : U32}
      Equal.trans(U32, Ob.Fns.go(f, 0), 0, Ob.Fns.go(g, 0), One.go.zero(f), Equal.sym(U32, Ob.Fns.go(g, 0), 0, One.go.zero(g)))
    case Inr{Tuple{+v, Tuple{+e, k}}}:
      %e : {Ob.Fns.go(f, _) == Ob.Fns.go(g, _) : U32}
      h(v, k, Equal.trans(U32, One.Key(v), x, One.Key(w), e, ex))

# the numbers of two homes for w are the same, when they are for each v that fits and has the
# key of w
def keyed(+f: Ob.Fns, +g: Ob.Fns, +w: Nat, h: @+v: Nat -> {Nu.fits(32n, 1n+v) == True{} : Bool} -> {One.Key(v) == One.Key(w) : U32} -> {Ob.Fns.at(f, v) == Ob.Fns.at(g, v) : U32}) -> {Ob.Fns.at(f, w) == Ob.Fns.at(g, w) : U32}:
  keyed.at(f, g, One.Key(w), w, One.small(One.Key(w)), {==}, h)

# A home that stays
# -----------------

# the turns: t comes after u and ts, and its step starts from the program before it
def Now(+t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns()) -> Lk.Linked:
  Tn.Turns.linked(Con{t, Con{u, ts}})

def Old(+u: Tn.Turn, +ts: Tn.Turns()) -> Lk.Linked:
  Tn.Turns.linked(Con{u, ts})

def Labels(+l: Lk.Linked) -> L.Names():
  Lk.Labels.others(Lk.Linked.labels(l))

# the home h is not among those that go out; no label that is in use has another number;
# and o is the object of h
def Given(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj) -> Data:
  K.P2(T.Is(deep), K.P2(Tn.Right(Con{t, Con{u, ts}}), K.P2(T.Kept(deep, t, Con{u, ts}),
    K.P2({En.Homes.are_in(Q.Out(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)), Nt.Home.def{s, k}) == False{} : Bool},
      K.P2({Labels(Now(t, u, ts)) == Labels(Old(u, ts)) : L.Names()}, {G.Get(Tn.Turns.homes(Con{t, Con{u, ts}}), Nt.Home.def{s, k}) == Some{o} : G.Obj()})))))

def g.deep(-deep: Nat, -t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), -s: Nt.Side, -k: Name(), -o: Ob.Obj, g: Given(deep, t, u, ts, s, k, o)) -> T.Is(deep):
  (a, _) = g
  a

def g.right(-deep: Nat, -t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), -s: Nt.Side, -k: Name(), -o: Ob.Obj, g: Given(deep, t, u, ts, s, k, o)) -> Tn.Right(Con{t, Con{u, ts}}):
  (_, (a, _)) = g
  a

def g.kept(-deep: Nat, -t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), -s: Nt.Side, -k: Name(), -o: Ob.Obj, g: Given(deep, t, u, ts, s, k, o)) -> T.Kept(deep, t, Con{u, ts}):
  (_, (_, (a, _))) = g
  a

def g.out(-deep: Nat, -t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), -s: Nt.Side, -k: Name(), -o: Ob.Obj, g: Given(deep, t, u, ts, s, k, o)) ->
  {En.Homes.are_in(Q.Out(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)), Nt.Home.def{s, k}) == False{} : Bool}:
  (_, (_, (_, (a, _)))) = g
  a

def g.labels(-deep: Nat, -t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), -s: Nt.Side, -k: Name(), -o: Ob.Obj, g: Given(deep, t, u, ts, s, k, o)) -> {Labels(Now(t, u, ts)) == Labels(Old(u, ts)) : L.Names()}:
  (_, (_, (_, (_, (a, _))))) = g
  a

def g.obj(-deep: Nat, -t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), -s: Nt.Side, -k: Name(), -o: Ob.Obj, g: Given(deep, t, u, ts, s, k, o)) -> {G.Get(Tn.Turns.homes(Con{t, Con{u, ts}}), Nt.Home.def{s, k}) == Some{o} : G.Obj()}:
  (_, (_, (_, (_, (_, a))))) = g
  a

# what the choice of the homes says of each home of g
def used.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, +rest: G.Reg(), +us: Tn.Users(), ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, x => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()},
  w: Tn.Uses(Ob.Obj.homes(q, Nil{}), En.Home.name(i), us), ih: {G.Get(rest, h) == Some{o} : G.Obj()} -> Tn.Uses(Ob.Obj.homes(o, Nil{}), En.Home.name(h), us)) -> Tn.Uses(Ob.Obj.homes(o, Nil{}), En.Home.name(h), us):
  match c:
    case LT{}:
      K.none.some(Ob.Obj, Tn.Uses(Ob.Obj.homes(o, Nil{}), En.Home.name(h), us), o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : Tn.Uses(Ob.Obj.homes(_, Nil{}), En.Home.name(h), us)
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : Tn.Uses(Ob.Obj.homes(q, Nil{}), En.Home.name(_), us)
      w
    case GT{}:
      ih(e)

def used.at(g: G.Reg(), +us: Tn.Users(), +h: Nt.Home, +o: Ob.Obj, w: Tn.Used(g, us), e: {G.Get(g, h) == Some{o} : G.Obj()}) -> Tn.Uses(Ob.Obj.homes(o, Nil{}), En.Home.name(h), us):
  match g:
    case Nil{}:
      K.none.some(Ob.Obj, Tn.Uses(Ob.Obj.homes(o, Nil{}), En.Home.name(h), us), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = w
      used.if(Lk.Home.cmp(h, i), h, i, q, o, rest, us, {==}, e, a, x => used.at(rest, us, h, o, b, x))

def odd.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, +rest: G.Reg(), +os: Q.Homes(), ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, x => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()},
  w: {Bool.or(Lk.Home.keeps(i, q), En.Homes.are_in(os, i)) == True{} : Bool}, ih: {G.Get(rest, h) == Some{o} : G.Obj()} -> {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}) -> {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}:
  match c:
    case LT{}:
      K.none.some(Ob.Obj, {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}, o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : {Bool.or(Lk.Home.keeps(h, _), En.Homes.are_in(os, h)) == True{} : Bool}
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {Bool.or(Lk.Home.keeps(_, q), En.Homes.are_in(os, _)) == True{} : Bool}
      w
    case GT{}:
      ih(e)

def odd.at(g: G.Reg(), +os: Q.Homes(), +h: Nt.Home, +o: Ob.Obj, w: Tn.Odd(g, os), e: {G.Get(g, h) == Some{o} : G.Obj()}) -> {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}:
  match g:
    case Nil{}:
      K.none.some(Ob.Obj, {Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}, o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, b) = w
      odd.if(Lk.Home.cmp(h, i), h, i, q, o, rest, os, {==}, e, a, x => odd.at(rest, os, h, o, b, x))

def chosen.used(-t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), c: Tn.Chosen(t, Con{u, ts})) -> Tn.Used(Tn.Turns.homes(Con{t, Con{u, ts}}), Tn.Turn.users(t)):
  (a, _) = c
  a

def chosen.odd(-t: Tn.Turn, -u: Tn.Turn, -ts: Tn.Turns(), c: Tn.Chosen(t, Con{u, ts})) -> Tn.Odd(Tn.Turns.homes(Con{t, Con{u, ts}}), Tn.Turn.odd(t)):
  (_, a) = c
  a

# FACT: a home that stays is among the users of each home that it names
def g.uses(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o)) -> Tn.Uses(Ob.Obj.homes(o, Nil{}), k, Tn.Turn.users(t)):
  used.at(Tn.Turns.homes(Con{t, Con{u, ts}}), Tn.Turn.users(t), Nt.Home.def{s, k}, o, chosen.used(t, u, ts, Gd.right.chosen(t, Con{u, ts}, g.right(deep, t, u, ts, s, k, o, g))), g.obj(deep, t, u, ts, s, k, o, g))

def or.left(a: Bool, -b: Bool, e: {Bool.or(a, b) == True{} : Bool}, n: {b == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, n), e)

# FACT: and it names no hidden function of another one
def g.keeps(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o)) -> {Lk.Home.keeps(Nt.Home.def{s, k}, o) == True{} : Bool}:
  +os = Tn.Turn.odd(t)
  or.left(Lk.Home.keeps(Nt.Home.def{s, k}, o), En.Homes.are_in(os, Nt.Home.def{s, k}), odd.at(Tn.Turns.homes(Con{t, Con{u, ts}}), os, Nt.Home.def{s, k}, o, chosen.odd(t, u, ts, Gd.right.chosen(t, Con{u, ts}, g.right(deep, t, u, ts, s, k, o, g))), g.obj(deep, t, u, ts, s, k, o, g)),
    Q.quiet.odd(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), os, s, k, g.out(deep, t, u, ts, s, k, o, g)))

# The numbers in its code
# -----------------------

def uses.at(js: Q.Homes(), +k: Name(), +us: Tn.Users(), +j: Nt.Home, u: Tn.Uses(js, k, us), e: Yes(En.Homes.are_in(js, j))) -> Yes(En.Names.has(En.Home.users(j, us), k)):
  match js:
    case Nil{}:
      K.ff(Yes(En.Names.has(En.Home.users(j, us), k)), e)
    case Con{+i, +rest}:
      (a, b) = u
      Q.or.case(En.Home.is_eq(i, j), En.Homes.are_in(rest, j), Yes(En.Names.has(En.Home.users(j, us), k)), e,
        x => (%O.home.eq(i, j, E.is.eq(Lk.Home.cmp(i, j), x)) : Yes(En.Names.has(En.Home.users(_, us), k)); a), y => uses.at(rest, k, us, j, b, y))

# the homes of the tables of an object
def tab.homes(s: Nt.Side, o: Ob.Obj, +p: Ob.Place, +hh: U32, +nm: Name(), at: {P.At(p, Tab(s, o)) == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>}) -> Yes(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), Nt.Home.def{s, nm})):
  match s o:
    case Nt.Side.call{} Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}}:
      P.homes.at(p, cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), hh, nm, at)
    case Nt.Side.value{} Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}}:
      P.homes.keep(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nt.Home.def{Nt.Side.value{}, nm}, P.homes.at(p, vs, Nt.Side.value{}, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), hh, nm, at))
    case Nt.Side.tree{} Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}}:
      P.homes.keep(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nt.Home.def{Nt.Side.tree{}, nm},
        P.homes.keep(vs, Nt.Side.value{}, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}), Nt.Home.def{Nt.Side.tree{}, nm}, P.homes.at(p, ts, Nt.Side.tree{}, Nil{}, hh, nm, at)))

# hd: whether the function v of the home at the place p is hidden
def near.if(hd: Bool, +j: Nt.Home, +v: Nat, +us: Tn.Users(), +s: Nt.Side, +k: Name(), eh: {Lk.Home.hides(j, v) == hd : Bool}, own: Yes(Lk.Home.hides(j, v)) -> Yes(En.Home.is_eq(j, Nt.Home.def{s, k})), has: Yes(En.Names.has(En.Home.users(j, us), k))) ->
  Yes(Bool.or(En.Home.is_eq(j, Nt.Home.def{s, k}), Bool.and(Bool.not(hd), En.Names.has(En.Home.users(j, us), k)))):
  match hd:
    case True{}:
      St.or.l(En.Home.is_eq(j, Nt.Home.def{s, k}), False{}, own(eh))
    case False{}:
      St.or.r(En.Home.is_eq(j, Nt.Home.def{s, k}), En.Names.has(En.Home.users(j, us), k), has)

# whether the code can name the function w at the place p
def May(+s2: Nt.Side, +w: Nat, +p: Ob.Place, +s: Nt.Side, +k: Name(), +o: Ob.Obj) -> Data:
  Yes(Lk.Place.may(s2, w, p, Lk.Home.place(Nt.Home.def{s, k}, Lk.Obj.tables(o))))

def near(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +s2: Nt.Side, +nm: Name(), +p: Ob.Place, +hh: U32, +at: {P.At(p, Tab(s2, o)) == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>},
  +v: Nat, +w: Nat, +key: {One.Key(v) == One.Key(w) : U32}, +low: Ol.Fits(v), +may: May(s2, w, p, s, k, o)) -> Yes(Q.Near(Nt.Home.def{s2, nm}, v, Tn.Turn.users(t), s, k)):
  near.if(Lk.Home.hides(Nt.Home.def{s2, nm}, v), Nt.Home.def{s2, nm}, v, Tn.Turn.users(t), s, k, {==}, hd => own.at(s2, v, w, o, s, k, nm, p, hh, key, low, at, hd, may),
    uses.at(Ob.Obj.homes(o, Nil{}), k, Tn.Turn.users(t), Nt.Home.def{s2, nm}, g.uses(deep, t, u, ts, s, k, o, g), tab.homes(s2, o, p, hh, nm, at)))

# the number of the function v of the home there has not changed
def num.same(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +j: Nt.Home, +d: Ol.Def(j), +v: Nat, +low: Ol.Fits(v), +n: Yes(Q.Near(j, v, Tn.Turn.users(t), s, k))) ->
  {Me.Num(Lk.Linked.members(Now(t, u, ts)), j, v) == Me.Num(Lk.Linked.members(Old(u, ts)), j, v) : U32}:
  +c = Ob.Body.filler()
  +es = Tn.Turn.edits(t)
  +ps = Qn.Puts(deep, t, Con{u, ts})
  +ot = g.out(deep, t, u, ts, s, k, o, g)
  Equal.trans(U32, Me.Num(Lk.Linked.members(Now(t, u, ts)), j, v), Nb.Num.fn(Now(t, u, ts), j, v), Me.Num(Lk.Linked.members(Old(u, ts)), j, v), Mb.num.of(j, Now(t, u, ts), v, d),
    Equal.trans(U32, Nb.Num.fn(Now(t, u, ts), j, v), Nb.Num.fn(Old(u, ts), j, v), Me.Num(Lk.Linked.members(Old(u, ts)), j, v),
      Qn.stays(deep, g.deep(deep, t, u, ts, s, k, o, g), t, u, ts, g.right(deep, t, u, ts, s, k, o, g), g.kept(deep, t, u, ts, s, k, o, g), j, d, v, low, c,
        Q.quiet.put(es, ps, Tn.Turn.users(t), Tn.Turn.odd(t), s, k, ot, j, v, c, n), Q.quiet.cut(es, ps, Tn.Turn.users(t), Tn.Turn.odd(t), s, k, ot, j, v, c, n)),
      Equal.sym(U32, Me.Num(Lk.Linked.members(Old(u, ts)), j, v), Nb.Num.fn(Old(u, ts), j, v), Mb.num.of(j, Old(u, ts), v, d))))

# the number at the function w of the name nm, whose hash is hh in the table of the object
def Fns(+ms: Me.Members(), +s: Nt.Side, +hh: U32, +nm: Name(), +w: Nat) -> U32:
  Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Lk.Homes.side(Lk.Member, s, ms), hh, hh, nm)), w)

def fns.none(+ms: Me.Members(), +s: Nt.Side, +hh: U32, +nm: Name(), +w: Nat, a: Tr.All(ms), +n: {U32.is_eq(hh, Nm.Name.hash(nm)) == False{} : Bool}) -> {Fns(ms, s, hh, nm, w) == 0 : U32}:
  %Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.find(Lk.Member, Lk.Homes.side(Lk.Member, s, ms), hh, hh, nm), None{}, Tr.wrong(Lk.Homes.side(Lk.Member, s, ms), hh, hh, nm, Tr.side(s, ms, a), n)) : {Ob.Fns.at(Lk.Member.fns(_), w) == 0 : U32}
  {==}

def fns.num(+ms: Me.Members(), +s: Nt.Side, +nm: Name(), +w: Nat) -> {Fns(ms, s, Nm.Name.hash(nm), nm, w) == Me.Num(ms, Nt.Home.def{s, nm}, w) : U32}:
  %Equal.sym(Maybe<&2, Lk.Member>, Nm.Trie.find(Lk.Member, Lk.Homes.side(Lk.Member, s, ms), Nm.Name.hash(nm), Nm.Name.hash(nm), nm), Lk.Homes.get(Lk.Member, Nt.Home.def{s, nm}, ms), mem.is(s, nm, ms)) : {Ob.Fns.at(Lk.Member.fns(_), w) == Me.Num(ms, Nt.Home.def{s, nm}, w) : U32}
  {==}

def nums.all(+m: Me.Members(), +n: Me.Members(), +j: Nt.Home, +w: Nat, h: @+v: Nat -> {Nu.fits(32n, 1n+v) == True{} : Bool} -> {One.Key(v) == One.Key(w) : U32} -> {Me.Num(m, j, v) == Me.Num(n, j, v) : U32}) -> {Me.Num(m, j, w) == Me.Num(n, j, w) : U32}:
  keyed(Lk.Member.fns(Lk.Homes.get(Lk.Member, j, m)), Lk.Member.fns(Lk.Homes.get(Lk.Member, j, n)), w, h)

# b: whether the hash is that of the name
def fns.if(b: Bool, +m: Me.Members(), +n: Me.Members(), +s: Nt.Side, +hh: U32, +nm: Name(), +w: Nat, am: Tr.All(m), an: Tr.All(n), +eb: {U32.is_eq(hh, Nm.Name.hash(nm)) == b : Bool},
  h: @+v: Nat -> {Nu.fits(32n, 1n+v) == True{} : Bool} -> {One.Key(v) == One.Key(w) : U32} -> {Me.Num(m, Nt.Home.def{s, nm}, v) == Me.Num(n, Nt.Home.def{s, nm}, v) : U32}) -> {Fns(m, s, hh, nm, w) == Fns(n, s, hh, nm, w) : U32}:
  match b:
    case True{}:
      %Equal.sym(U32, hh, Nm.Name.hash(nm), L.u32.is(hh, Nm.Name.hash(nm), eb)) : {Fns(m, s, _, nm, w) == Fns(n, s, _, nm, w) : U32}
      Equal.trans(U32, Fns(m, s, Nm.Name.hash(nm), nm, w), Me.Num(m, Nt.Home.def{s, nm}, w), Fns(n, s, Nm.Name.hash(nm), nm, w), fns.num(m, s, nm, w),
        Equal.trans(U32, Me.Num(m, Nt.Home.def{s, nm}, w), Me.Num(n, Nt.Home.def{s, nm}, w), Fns(n, s, Nm.Name.hash(nm), nm, w), nums.all(m, n, Nt.Home.def{s, nm}, w, h), Equal.sym(U32, Fns(n, s, Nm.Name.hash(nm), nm, w), Me.Num(n, Nt.Home.def{s, nm}, w), fns.num(n, s, nm, w))))
    case False{}:
      Equal.trans(U32, Fns(m, s, hh, nm, w), 0, Fns(n, s, hh, nm, w), fns.none(m, s, hh, nm, w, am, eb), Equal.sym(U32, Fns(n, s, hh, nm, w), 0, fns.none(n, s, hh, nm, w, an, eb)))

# what is at the place: x
def spot.same(x: Maybe<&2, P.Spot>, +m: Me.Members(), +n: Me.Members(), +s: Nt.Side, +w: Nat, am: Tr.All(m), an: Tr.All(n),
  h: @+hh: U32 -> @+nm: Name() -> {x == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>} -> @+v: Nat -> {Nu.fits(32n, 1n+v) == True{} : Bool} -> {One.Key(v) == One.Key(w) : U32} -> {Me.Num(m, Nt.Home.def{s, nm}, v) == Me.Num(n, Nt.Home.def{s, nm}, v) : U32}) ->
  {Ob.Fns.at(P.Fns.of(x, Lk.Homes.side(Lk.Member, s, m)), w) == Ob.Fns.at(P.Fns.of(x, Lk.Homes.side(Lk.Member, s, n)), w) : U32}:
  match x:
    case None{}:
      {==}
    case Some{P.Spot{+hh, +nm}}:
      fns.if(U32.is_eq(hh, Nm.Name.hash(nm)), m, n, s, hh, nm, w, am, an, {==}, h(hh, nm, {==}))

def place.num(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +s2: Nt.Side, +nm: Name(), +p: Ob.Place, +hh: U32, +at: {P.At(p, Tab(s2, o)) == Some{P.Spot{hh, nm}} : Maybe<&2, P.Spot>},
  +v: Nat, +w: Nat, +low: Ol.Fits(v), +key: {One.Key(v) == One.Key(w) : U32}, +may: May(s2, w, p, s, k, o)) -> {Me.Num(Lk.Linked.members(Now(t, u, ts)), Nt.Home.def{s2, nm}, v) == Me.Num(Lk.Linked.members(Old(u, ts)), Nt.Home.def{s2, nm}, v) : U32}:
  num.same(deep, t, u, ts, s, k, o, g, Nt.Home.def{s2, nm}, {==}, v, low, near(deep, t, u, ts, s, k, o, g, s2, nm, p, hh, at, v, w, key, low, may))

# FACT: the number that the linker writes for a function of the code is the same
def fn.same(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +s2: Nt.Side, +p: Ob.Place, +w: Nat, +may: May(s2, w, p, s, k, o)) ->
  {Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Now(t, u, ts))) == Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Old(u, ts))) : U32}:
  +l = Now(t, u, ts)
  +e = Old(u, ts)
  Equal.trans(U32, Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Now(t, u, ts))), Ob.Fns.at(P.Fns.of(P.At(p, Tab(s2, o)), Mems(s2, Now(t, u, ts))), w), Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Old(u, ts))), fn.is(s2, p, w, o, Now(t, u, ts)),
    Equal.trans(U32, Ob.Fns.at(P.Fns.of(P.At(p, Tab(s2, o)), Mems(s2, Now(t, u, ts))), w), Ob.Fns.at(P.Fns.of(P.At(p, Tab(s2, o)), Mems(s2, Old(u, ts))), w), Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Old(u, ts))),
      spot.same(P.At(p, Tab(s2, o)), Lk.Linked.members(Now(t, u, ts)), Lk.Linked.members(Old(u, ts)), s2, w, Tr.turns(Con{t, Con{u, ts}}), Tr.turns(Con{u, ts}),
        hh => nm => at => v => low => key => place.num(deep, t, u, ts, s, k, o, g, s2, nm, p, hh, at, v, w, low, key, may)),
      Equal.sym(U32, Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Old(u, ts))), Ob.Fns.at(P.Fns.of(P.At(p, Tab(s2, o)), Mems(s2, Old(u, ts))), w), fn.is(s2, p, w, o, Old(u, ts)))))

# The labels in its code
# ----------------------

# the labels of the program after the turn t, as operations
def Ops(+t: Tn.Turn, +ts: Tn.Turns()) -> L.Ops():
  Fi.Program.ops(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))

def alone.is(+t: Tn.Turn, +ts: Tn.Turns()) -> {Lk.Linked.labels(La.Alone(t, ts)) == L.Run(Ops(t, ts)) : Lk.Labels}:
  Fi.first.labels(Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}))

def ops.at(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), +x: U32) -> {Lk.Labels.at(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), x) == Lk.Labels.at(L.Run(Ops(t, ts)), x) : L.Uses()}:
  %alone.is(t, ts) : {Lk.Labels.at(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), x) == Lk.Labels.at(_, x) : L.Uses()}
  La.the_turns_labels(t, ts, c, x)

def ops.others(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts)) -> {Labels(Tn.Turns.linked(Con{t, ts})) == Lk.Labels.others(L.Run(Ops(t, ts))) : L.Names()}:
  %alone.is(t, ts) : {Labels(Tn.Turns.linked(Con{t, ts})) == Lk.Labels.others(_) : L.Names()}
  La.the_turns_others(t, ts, c)

def number.by(+a: Lk.Labels, +b: Lk.Labels, +h: U32, +k: Name(), e: {Lk.Labels.at(a, Lk.Label.cell(h)) == Lk.Labels.at(b, Lk.Label.cell(h)) : L.Uses()}, f: {Lk.Labels.others(a) == Lk.Labels.others(b) : L.Names()}) -> {Lk.Label.number(h, k, a) == Lk.Label.number(h, k, b) : U32}:
  +c = Lk.Label.cell(h)
  Equal.trans(U32, Lk.Label.number(h, k, a), Ql.Number(Lk.Uses.is_first(Lk.Labels.at(a, c), k), c, Lk.Labels.others(a), k), Lk.Label.number(h, k, b), Ql.number.is(h, k, a),
    (%Equal.sym(L.Uses(), Lk.Labels.at(a, c), Lk.Labels.at(b, c), e) : {Ql.Number(Lk.Uses.is_first(_, k), c, Lk.Labels.others(a), k) == Lk.Label.number(h, k, b) : U32};
     %Equal.sym(L.Names(), Lk.Labels.others(a), Lk.Labels.others(b), f) : {Ql.Number(Lk.Uses.is_first(Lk.Labels.at(b, c), k), c, _, k) == Lk.Label.number(h, k, b) : U32};
     Equal.sym(U32, Lk.Label.number(h, k, b), Ql.Number(Lk.Uses.is_first(Lk.Labels.at(b, c), k), c, Lk.Labels.others(b), k), Ql.number.is(h, k, b))))

def ops.number(+t: Tn.Turn, +ts: Tn.Turns(), +c: La.Comes(t, ts), +h: U32, +k: Name()) -> {Lk.Label.number(h, k, Lk.Linked.labels(Tn.Turns.linked(Con{t, ts}))) == Lk.Label.number(h, k, L.Run(Ops(t, ts))) : U32}:
  number.by(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), L.Run(Ops(t, ts)), h, k, ops.at(t, ts, c, Lk.Label.cell(h)), ops.others(t, ts, c))

# a label of an object is in use
def users.if(c: Cmp, +k: Name(), +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, +rest: G.Reg(), e: {G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, x => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))) == Some{o} : G.Obj()},
  +n: Yes(Nat.is_lt(0n, Al.Uses(o, k))), ih: {G.Get(rest, h) == Some{o} : G.Obj()} -> Yes(Nat.is_lt(0n, Al.Users(rest, k)))) -> Yes(Nat.is_lt(0n, Nat.add(Al.Uses(q, k), Al.Users(rest, k)))):
  match c:
    case LT{}:
      K.none.some(Ob.Obj, Yes(Nat.is_lt(0n, Nat.add(Al.Uses(q, k), Al.Users(rest, k)))), o, e)
    case EQ{}:
      P.some.l(Al.Uses(q, k), Al.Users(rest, k), (%Equal.sym(Ob.Obj, q, o, K.some.inj(Ob.Obj, q, o, e)) : Yes(Nat.is_lt(0n, Al.Uses(_, k))); n))
    case GT{}:
      P.some.r(Al.Uses(q, k), Al.Users(rest, k), ih(e))

def users.at(g: G.Reg(), +k: Name(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(g, h) == Some{o} : G.Obj()}, +n: Yes(Nat.is_lt(0n, Al.Uses(o, k)))) -> Yes(Nat.is_lt(0n, Al.Users(g, k))):
  match g:
    case Nil{}:
      K.none.some(Ob.Obj, Yes(Nat.is_lt(0n, 0n)), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      users.if(Lk.Home.cmp(h, i), k, h, i, q, o, rest, e, n, x => users.at(rest, k, h, o, x, n))

def used.of(n: Nat, +os: L.Ops(), +k: Name(), e: {L.Look(Lk.Labels.at(L.Run(os), L.Cell(k)), k) == L.Seen(k, n) : Maybe<&2, Lk.Use>}, h: Yes(Nat.is_lt(0n, n))) -> Ql.Used(os, k):
  match n:
    case 0n:
      K.ff(Ql.Used(os, k), h)
    case 1n++m:
      (Lk.Use{k, 1n+m}, e)

def ops.used(+t: Tn.Turn, +ts: Tn.Turns(), +h: Nt.Home, +o: Ob.Obj, +k: Name(), e: {G.Get(Tn.Turns.homes(Con{t, ts}), h) == Some{o} : G.Obj()}, n: Yes(Nat.is_lt(0n, Al.Uses(o, k)))) -> Ql.Used(Ops(t, ts), k):
  +g = Tn.Turns.homes(Con{t, ts})
  +os = Ops(t, ts)
  used.of(L.Count(os, k), os, k, L.at.find(os, k), (%Equal.sym(Nat, L.Count(os, k), Nat.add(Al.Uses(Tn.Turn.runtime(t), k), Al.Users(g, k)), Al.program.users(Tn.Turn.runtime(t), g, k)) : Yes(Nat.is_lt(0n, _)); P.some.r(Al.Uses(Tn.Turn.runtime(t), k), Al.Users(g, k), users.at(g, k, h, o, e, n))))

# FACT: the home had this object before the turn
def g.old(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o)) -> {G.Get(Tn.Turns.homes(Con{u, ts}), Nt.Home.def{s, k}) == Some{o} : G.Obj()}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +es = Tn.Turn.edits(t)
  +g1 = Tn.Turns.homes(Con{u, ts})
  Equal.trans(G.Obj(), G.Get(g1, h), G.After(es, h, G.Get(g1, h)), Some{o}, Equal.sym(G.Obj(), G.After(es, h, G.Get(g1, h)), G.Get(g1, h), E.after.quiet(es, h, G.Get(g1, h), Q.quiet.edit(es, Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t), s, k, g.out(deep, t, u, ts, s, k, o, g)))),
    (%G.edits.get(es, g1, h, Th.turns.is(Con{u, ts})) : {_ == Some{o} : G.Obj()}; g.obj(deep, t, u, ts, s, k, o, g)))

def runs.others(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o)) -> {Lk.Labels.others(L.Run(Ops(t, Con{u, ts}))) == Lk.Labels.others(L.Run(Ops(u, ts))) : L.Names()}:
  +r = g.right(deep, t, u, ts, s, k, o, g)
  Equal.trans(L.Names(), Lk.Labels.others(L.Run(Ops(t, Con{u, ts}))), Labels(Now(t, u, ts)), Lk.Labels.others(L.Run(Ops(u, ts))), Equal.sym(L.Names(), Labels(Now(t, u, ts)), Lk.Labels.others(L.Run(Ops(t, Con{u, ts}))), ops.others(t, Con{u, ts}, Gd.comes(t, Con{u, ts}, r))),
    Equal.trans(L.Names(), Labels(Now(t, u, ts)), Labels(Old(u, ts)), Lk.Labels.others(L.Run(Ops(u, ts))), g.labels(deep, t, u, ts, s, k, o, g), ops.others(u, ts, Gd.comes(u, ts, Gd.right.before(t, Con{u, ts}, r)))))

# x: what is at the place p of the labels
def label.same(x: Maybe<&2, P.Spot>, +deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +p: Ob.Place, +e: {P.At(p, Lk.Obj.labels(o)) == x : Maybe<&2, P.Spot>}) ->
  {P.Kind.of(x, Lk.Linked.labels(Now(t, u, ts))) == P.Kind.of(x, Lk.Linked.labels(Old(u, ts))) : U32}:
  match x:
    case None{}:
      {==}
    case Some{P.Spot{+hh, +nm}}:
      +r = g.right(deep, t, u, ts, s, k, o, g)
      +n = {P.nodes.at(p, Lk.Obj.labels(o), hh, nm, e) : Yes(Nat.is_lt(0n, Al.Uses(o, nm)))}
      Equal.trans(U32, Lk.Label.number(hh, nm, Lk.Linked.labels(Now(t, u, ts))), Lk.Label.number(hh, nm, L.Run(Ops(t, Con{u, ts}))), Lk.Label.number(hh, nm, Lk.Linked.labels(Old(u, ts))), ops.number(t, Con{u, ts}, Gd.comes(t, Con{u, ts}, r), hh, nm),
        Equal.trans(U32, Lk.Label.number(hh, nm, L.Run(Ops(t, Con{u, ts}))), Lk.Label.number(hh, nm, L.Run(Ops(u, ts))), Lk.Label.number(hh, nm, Lk.Linked.labels(Old(u, ts))),
          Ql.number.same(Ops(t, Con{u, ts}), Ops(u, ts), hh, nm, runs.others(deep, t, u, ts, s, k, o, g), ops.used(t, Con{u, ts}, Nt.Home.def{s, k}, o, nm, g.obj(deep, t, u, ts, s, k, o, g), n), ops.used(u, ts, Nt.Home.def{s, k}, o, nm, g.old(deep, t, u, ts, s, k, o, g), n)),
          Equal.sym(U32, Lk.Label.number(hh, nm, Lk.Linked.labels(Old(u, ts))), Lk.Label.number(hh, nm, L.Run(Ops(u, ts))), ops.number(u, ts, Gd.comes(u, ts, Gd.right.before(t, Con{u, ts}, r)), hh, nm))))

# FACT: the number that the linker writes for a label of the code is the same
def kind.same(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +p: Ob.Place) -> {Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))) == Ob.Rows.kind(p, Lk.Linked.rows(o, Old(u, ts))) : U32}:
  Equal.trans(U32, Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), P.Kind.of(P.At(p, Lk.Obj.labels(o)), Lk.Linked.labels(Now(t, u, ts))), Ob.Rows.kind(p, Lk.Linked.rows(o, Old(u, ts))), kind.is(p, o, Now(t, u, ts)),
    Equal.trans(U32, P.Kind.of(P.At(p, Lk.Obj.labels(o)), Lk.Linked.labels(Now(t, u, ts))), P.Kind.of(P.At(p, Lk.Obj.labels(o)), Lk.Linked.labels(Old(u, ts))), Ob.Rows.kind(p, Lk.Linked.rows(o, Old(u, ts))), label.same(P.At(p, Lk.Obj.labels(o)), deep, t, u, ts, s, k, o, g, p, {==}),
      Equal.sym(U32, Ob.Rows.kind(p, Lk.Linked.rows(o, Old(u, ts))), P.Kind.of(P.At(p, Lk.Obj.labels(o)), Lk.Linked.labels(Old(u, ts))), kind.is(p, o, Old(u, ts)))))

# Bytes
# -----

def Bs() -> Data:
  List<&2, Word(8n)>

def Own(+s: Nt.Side, +k: Name(), +o: Ob.Obj) -> Maybe<&2, Ob.Place>:
  Lk.Home.place(Nt.Home.def{s, k}, Lk.Obj.tables(o))

def parts.same(ps: List<&2, Ob.Part>, +deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), +r: Bs(), +e: Yes(Lk.Parts.keep(ps, Own(s, k, o)))) ->
  {Ob.Parts.bytes(ps, Lk.Linked.rows(o, Now(t, u, ts)), r) == Ob.Parts.bytes(ps, Lk.Linked.rows(o, Old(u, ts)), r) : Bs()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, By.Put(b, r), e)
    case Con{Ob.Part.two{+y}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, By.Put(y, By.Put(U32.shrn(y, 8n), r)), e)
    case Con{Ob.Part.three{+y}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, By.Put(y, By.Put(U32.shrn(y, 8n), By.Put(U32.shrn(y, 16n), r))), e)
    case Con{Ob.Part.half{+y0, +y1, +y2, +y3}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Four(y3, Ob.Four(y2, Ob.Four(y1, Ob.Four(y0, r)))), e)
    case Con{Ob.Part.pair{+y0, +y1}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Four(y1, Ob.Four(y0, r)), e)
    case Con{Ob.Part.four{+w}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Four(w, r), e)
    case Con{Ob.Part.eight{+x0, +x1, +x2, +x3, +x4, +x5, +x6, +x7}, +rest}:
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Four(x7, Ob.Four(x6, Ob.Four(x5, Ob.Four(x4, Ob.Four(x3, Ob.Four(x2, Ob.Four(x1, Ob.Four(x0, r)))))))), e)
    case Con{Ob.Part.fn{+s2, +p, +w}, +rest}:
      +a = Lk.Place.may(s2, w, p, Own(s, k, o))
      +b = Lk.Parts.keep(rest, Own(s, k, o))
      %fn.same(deep, t, u, ts, s, k, o, g, s2, p, w, K.and.l(a, b, e)) :
        {Ob.Parts.bytes(rest, Lk.Linked.rows(o, Now(t, u, ts)), Ob.Leb4(Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Now(t, u, ts))), r)) == Ob.Parts.bytes(rest, Lk.Linked.rows(o, Old(u, ts)), Ob.Leb4(_, r)) : Bs()}
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Leb4(Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Now(t, u, ts))), r), K.and.r(a, b, e))
    case Con{Ob.Part.kind{+p}, +rest}:
      %kind.same(deep, t, u, ts, s, k, o, g, p) :
        {Ob.Parts.bytes(rest, Lk.Linked.rows(o, Now(t, u, ts)), Ob.Leb4(Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), r)) == Ob.Parts.bytes(rest, Lk.Linked.rows(o, Old(u, ts)), Ob.Leb4(_, r)) : Bs()}
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Leb4(Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), r), e)
    case Con{Ob.Part.fn_low{+s2, +p, +w}, +rest}:
      +a = Lk.Place.may(s2, w, p, Own(s, k, o))
      +b = Lk.Parts.keep(rest, Own(s, k, o))
      %fn.same(deep, t, u, ts, s, k, o, g, s2, p, w, K.and.l(a, b, e)) :
        {Ob.Parts.bytes(rest, Lk.Linked.rows(o, Now(t, u, ts)), Ob.Low4(Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Now(t, u, ts))), r)) == Ob.Parts.bytes(rest, Lk.Linked.rows(o, Old(u, ts)), Ob.Low4(_, r)) : Bs()}
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Low4(Ob.Rows.fn(s2, p, w, Lk.Linked.rows(o, Now(t, u, ts))), r), K.and.r(a, b, e))
    case Con{Ob.Part.kind_low{+p}, +rest}:
      %kind.same(deep, t, u, ts, s, k, o, g, p) :
        {Ob.Parts.bytes(rest, Lk.Linked.rows(o, Now(t, u, ts)), Ob.Low4(Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), r)) == Ob.Parts.bytes(rest, Lk.Linked.rows(o, Old(u, ts)), Ob.Low4(_, r)) : Bs()}
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Low4(Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), r), e)
    case Con{Ob.Part.ctor{+p, +a, +b}, +rest}:
      %kind.same(deep, t, u, ts, s, k, o, g, p) :
        {Ob.Parts.bytes(rest, Lk.Linked.rows(o, Now(t, u, ts)), Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), a), b, r)) == Ob.Parts.bytes(rest, Lk.Linked.rows(o, Old(u, ts)), Ob.Ctor.bytes(Em.Hi(_, a), b, r)) : Bs()}
      parts.same(rest, deep, t, u, ts, s, k, o, g, Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, Lk.Linked.rows(o, Now(t, u, ts))), a), b, r), e)

# The function v of the home
# --------------------------

def Body.keep(b: Ob.Body, q: Maybe<&2, Ob.Place>) -> Bool:
  match b:
    case Ob.Body{_, _, ps}:
      Lk.Parts.keep(ps, q)

def keep.first(b: Ob.Body, rest: List<&2, Ob.Body>, +q: Maybe<&2, Ob.Place>) -> {Lk.Bodies.keep(Con{b, rest}, q) == Bool.and(Body.keep(b, q), Lk.Bodies.keep(rest, q)) : Bool}:
  match b:
    case Ob.Body{_, _, +ps}:
      {==}

def rev.keep(bs: List<&2, Ob.Body>, +r: List<&2, Ob.Body>, +q: Maybe<&2, Ob.Place>, e: Yes(Lk.Bodies.keep(bs, q)), f: Yes(Lk.Bodies.keep(r, q))) -> Yes(Lk.Bodies.keep(Lk.Bodies.rev(bs, r), q)):
  match bs:
    case Nil{}:
      f
    case Con{+b, +rest}:
      +w = {(%keep.first(b, rest, q) : Yes(_); e) : Yes(Bool.and(Body.keep(b, q), Lk.Bodies.keep(rest, q)))}
      rev.keep(rest, Con{b, r}, q, K.and.r(Body.keep(b, q), Lk.Bodies.keep(rest, q), w),
        (%Equal.sym(Bool, Lk.Bodies.keep(Con{b, r}, q), Bool.and(Body.keep(b, q), Lk.Bodies.keep(r, q)), keep.first(b, r, q)) : Yes(_); K.and.i(Body.keep(b, q), Lk.Bodies.keep(r, q), K.and.l(Body.keep(b, q), Lk.Bodies.keep(rest, q), w), f)))

def get.keep(bs: List<&2, Ob.Body>, v: Nat, +q: Maybe<&2, Ob.Place>, +b: Ob.Body, e: Yes(Lk.Bodies.keep(bs, q)), g: {List.get(&2, Ob.Body, bs, v) == Some{b} : Maybe<&2, Ob.Body>}) -> Yes(Body.keep(b, q)):
  match bs v:
    case Nil{} _:
      K.none.some(Ob.Body, Yes(Body.keep(b, q)), b, g)
    case Con{+c, +rest} 0n:
      %K.some.inj(Ob.Body, c, b, g) : Yes(Body.keep(_, q))
      K.and.l(Body.keep(c, q), Lk.Bodies.keep(rest, q), (%keep.first(c, rest, q) : Yes(_); e))
    case Con{+c, +rest} 1n++w:
      get.keep(rest, w, q, b, K.and.r(Body.keep(c, q), Lk.Bodies.keep(rest, q), (%keep.first(c, rest, q) : Yes(_); e)), g)

def obj.keep(o: Ob.Obj, +h: Nt.Home, +v: Nat, +b: Ob.Body, e: {Lk.Home.keeps(h, o) == True{} : Bool}, g: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>}) -> Yes(Body.keep(b, Lk.Home.place(h, Lk.Obj.tables(o)))):
  match o:
    case Ob.Obj{_, _, +bs, +tb}:
      get.keep(Lk.Bodies.rev(bs, Nil{}), v, Lk.Home.place(h, tb), b, rev.keep(bs, Nil{}, Lk.Home.place(h, tb), e, {==}), g)

# FACT: a function of the home has the same bytes
def body.same(b: Ob.Body, +deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Given(deep, t, u, ts, s, k, o), e: Yes(Body.keep(b, Own(s, k, o)))) ->
  {Ob.Body.bytes(b, Lk.Linked.rows(o, Now(t, u, ts)), Nil{}) == Ob.Body.bytes(b, Lk.Linked.rows(o, Old(u, ts)), Nil{}) : Bs()}:
  match b:
    case Ob.Body{_, +size, +ps}:
      Equal.cong(Bs(), Bs(), x => By.Uleb.nat(size, x), Ob.Parts.bytes(ps, Lk.Linked.rows(o, Now(t, u, ts)), Nil{}), Ob.Parts.bytes(ps, Lk.Linked.rows(o, Old(u, ts)), Nil{}), parts.same(ps, deep, t, u, ts, s, k, o, g, Nil{}, e))
