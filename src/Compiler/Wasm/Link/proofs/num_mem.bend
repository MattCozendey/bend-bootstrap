# Link: the members of a program
# ==============================
#
# What the maps from the homes say after a change (get.set, get.other), and what the new
# numbers of some functions change (numbers.num, numbers.obj).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Names/impl.bend as Nm
import ../../../Names/proof.bend as Np
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ./num_order.bend as O
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_fns.bend as Fn
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By

# Homes
# -----

def Apart(+h: Nt.Home, +i: Nt.Home) -> Data:
  {Cmp.is_eq(Lk.Home.cmp(h, i)) == False{} : Bool}

def get.set(-V: Data, h: Nt.Home, +m: Maybe<&2, V>, ms: Lk.Homes<V>, d: {E.Def.is(h) == True{} : Bool}) -> {Lk.Homes.get(V, h, Lk.Homes.set(V, h, m, ms)) == m : Maybe<&2, V>}:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, +k} Lk.Homes{+cs, _, _}:
      Np.get.same(V, k, m, cs)
    case Nt.Home.def{Nt.Side.value{}, +k} Lk.Homes{_, +vs, _}:
      Np.get.same(V, k, m, vs)
    case Nt.Home.def{Nt.Side.tree{}, +k} Lk.Homes{_, _, +ts}:
      Np.get.same(V, k, m, ts)
    case Nt.Home.rt{} _:
      K.ff({Lk.Homes.get(V, h, Lk.Homes.set(V, h, m, ms)) == m : Maybe<&2, V>}, d)

def name.apart(+j: O.Name(), +k: O.Name(), +r: Cmp, h: {Cmp.is_eq(Ord.Cmp.or(Lk.Name.cmp(j, k), u => r)) == False{} : Bool}, e: {r == EQ{} : Cmp}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  E.not.by(Sd.Name.is_eq(k, j), g => (%h : {True{} == _ : Bool};
    (%Np.name.eq(k, j, g) : {True{} == Cmp.is_eq(Ord.Cmp.or(Lk.Name.cmp(_, k), u => r)) : Bool};
     %Equal.sym(Cmp, Lk.Name.cmp(k, k), EQ{}, O.name.refl(k)) : {True{} == Cmp.is_eq(Ord.Cmp.or(_, u => r)) : Bool};
     %Equal.sym(Cmp, r, EQ{}, e) : {True{} == Cmp.is_eq(_) : Bool}; {==}) : {True{} == Cmp.is_eq(Ord.Cmp.or(Lk.Name.cmp(j, k), u => r)) : Bool}))

# the home i, when h changes
def get.other(-V: Data, h: Nt.Home, i: Nt.Home, +m: Maybe<&2, V>, ms: Lk.Homes<V>, +a: Apart(i, h)) -> {Lk.Homes.get(V, i, Lk.Homes.set(V, h, m, ms)) == Lk.Homes.get(V, i, ms) : Maybe<&2, V>}:
  match h i ms:
    case Nt.Home.rt{} _ _:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _} Nt.Home.rt{} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _} Nt.Home.rt{} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} Nt.Home.rt{} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Lk.Homes{+cs, _, _}:
      Np.get.other(V, j, k, m, cs, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.call{}, _} Nt.Home.def{Nt.Side.value{}, _} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _} Nt.Home.def{Nt.Side.tree{}, _} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Lk.Homes{_, +vs, _}:
      Np.get.other(V, j, k, m, vs, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.value{}, _} Nt.Home.def{Nt.Side.call{}, _} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _} Nt.Home.def{Nt.Side.tree{}, _} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Lk.Homes{_, _, +ts}:
      Np.get.other(V, j, k, m, ts, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.tree{}, _} Nt.Home.def{Nt.Side.call{}, _} Lk.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _} Nt.Home.def{Nt.Side.value{}, _} Lk.Homes{_, _, _}:
      {==}

# One number
# ----------

def Members() -> Data:
  Lk.Homes<Lk.Member>

# a number is put in place of what one finds
def trie.number(t: Nm.Trie<Lk.Member>, +b: U32, +h: U32, +k: O.Name(), +u: Nat, +n: U32) -> {Lk.Trie.number(t, b, h, k, u, n) == Nm.Trie.put(Lk.Member, t, b, h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, t, b, h, k), u, n)) : Nm.Trie<Lk.Member>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +l, +m, +lo, +hi}:
      {\{True: _ => {==}; \{False: \{True: Equal.cong(Nm.Trie<Lk.Member>, Nm.Trie<Lk.Member>, t2 => Nm.Trie.node{i, l, m, t2, hi}, Lk.Trie.number(lo, U32.shr(b), h, k, u, n), Nm.Trie.put(Lk.Member, lo, U32.shr(b), h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, lo, U32.shr(b), h, k), u, n)), trie.number(lo, U32.shr(b), h, k, u, n)); \{False: Equal.cong(Nm.Trie<Lk.Member>, Nm.Trie<Lk.Member>, t2 => Nm.Trie.node{i, l, m, lo, t2}, Lk.Trie.number(hi, U32.shr(b), h, k, u, n), Nm.Trie.put(Lk.Member, hi, U32.shr(b), h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, hi, U32.shr(b), h, k), u, n)), trie.number(hi, U32.shr(b), h, k, u, n)); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> {Nm.Put.if(Lk.Member, has2, zero2, x => Nm.Trie.node{i, l, Lk.Member.numbered(m, u, n), lo, hi}, x => Nm.Trie.node{i, l, m, Lk.Trie.number(lo, U32.shr(b), h, k, u, n), hi}, x => Nm.Trie.node{i, l, m, lo, Lk.Trie.number(hi, U32.shr(b), h, k, u, n)}) == Nm.Put.if(Lk.Member, has2, zero2, x => Nm.Trie.node{i, l, Lk.Member.numbered(Nm.Find.if(Lk.Member, has2, zero2, m, y => Nm.Trie.find(Lk.Member, lo, U32.shr(b), h, k), y => Nm.Trie.find(Lk.Member, hi, U32.shr(b), h, k)), u, n), lo, hi}, x => Nm.Trie.node{i, l, m, Nm.Trie.put(Lk.Member, lo, U32.shr(b), h, k, Lk.Member.numbered(Nm.Find.if(Lk.Member, has2, zero2, m, y => Nm.Trie.find(Lk.Member, lo, U32.shr(b), h, k), y => Nm.Trie.find(Lk.Member, hi, U32.shr(b), h, k)), u, n)), hi}, x => Nm.Trie.node{i, l, m, lo, Nm.Trie.put(Lk.Member, hi, U32.shr(b), h, k, Lk.Member.numbered(Nm.Find.if(Lk.Member, has2, zero2, m, y => Nm.Trie.find(Lk.Member, lo, U32.shr(b), h, k), y => Nm.Trie.find(Lk.Member, hi, U32.shr(b), h, k)), u, n))}) : Nm.Trie<Lk.Member>}}(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b))

# The numbers of some functions
# -----------------------------

def Its(+ms: Members(), +h: Nt.Home) -> G.Obj():
  Lk.Member.obj(Lk.Homes.get(Lk.Member, h, ms))

def Num(+ms: Members(), +h: Nt.Home, +u: Nat) -> U32:
  Ob.Fns.at(Lk.Member.fns(Lk.Homes.get(Lk.Member, h, ms)), u)

# a function with a number that fits
def Fine(+f: Lk.Func) -> Data:
  K.P2(F.Own(f), {N.fits(32n, 1n+F.U(f)) == True{} : Bool})

def number.is(f: Lk.Func, +i: U32, +ms: Members(), o: F.Own(f)) -> {Lk.Members.number(Lk.Put{f, i}, ms) == Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms) : Members()}:
  match f:
    case Lk.Func{+x, +h, +u, +a, +ds, +m, +w, +b}:
      %Equal.sym(Lk.Func, f, F.Fn(h, u, b), o) : {Lk.Members.number(Lk.Put{_, i}, ms) == Lk.Homes.set(Lk.Member, h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), u, i), ms) : Members()}
      {\{Nt.Home.def: \{Nt.Side.call: +k => \{Lk.Homes: +cs => +vs => +ts => Equal.cong(Nm.Trie<Lk.Member>, Members(), t => Lk.Homes{t, vs, ts}, Lk.Trie.number(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i), Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(Nm.Trie.get(Lk.Member, k, cs), u, i), cs), Np.to.get(Lk.Member, m2 => {Lk.Trie.number(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i) == Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(m2, u, i), cs) : Nm.Trie<Lk.Member>}, k, cs, trie.number(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i))); \{}}; \{Nt.Side.value: +k => \{Lk.Homes: +cs => +vs => +ts => Equal.cong(Nm.Trie<Lk.Member>, Members(), t => Lk.Homes{cs, t, ts}, Lk.Trie.number(vs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i), Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(Nm.Trie.get(Lk.Member, k, vs), u, i), vs), Np.to.get(Lk.Member, m2 => {Lk.Trie.number(vs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i) == Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(m2, u, i), vs) : Nm.Trie<Lk.Member>}, k, vs, trie.number(vs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i))); \{}}; \{Nt.Side.tree: +k => \{Lk.Homes: +cs => +vs => +ts => Equal.cong(Nm.Trie<Lk.Member>, Members(), t => Lk.Homes{cs, vs, t}, Lk.Trie.number(ts, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i), Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(Nm.Trie.get(Lk.Member, k, ts), u, i), ts), Np.to.get(Lk.Member, m2 => {Lk.Trie.number(ts, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i) == Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(m2, u, i), ts) : Nm.Trie<Lk.Member>}, k, ts, trie.number(ts, Nm.Name.hash(k), Nm.Name.hash(k), k, u, i))); \{}}; \{}}}}; \{Nt.Home.rt: _ => {==}; \{}}} : @h2: Nt.Home -> @ms2: Members() -> {Lk.Homes.number(h2, Lk.Home.hash(h2), u, i, ms2) == Lk.Homes.set(Lk.Member, h2, Lk.Member.numbered(Lk.Homes.get(Lk.Member, h2, ms2), u, i), ms2) : Members()}}(h, ms)

def numbered.obj(m: Maybe<&2, Lk.Member>, -u: Nat, -i: U32) -> {Lk.Member.obj(Lk.Member.numbered(m, u, i)) == Lk.Member.obj(m) : G.Obj()}:
  match m:
    case Some{Lk.Member{_, _}}:
      {==}
    case None{}:
      {==}

# FACT: a number changes no object
def number.obj(+f: Lk.Func, +i: U32, +ms: Members(), +h: Nt.Home, o: F.Own(f), d: {E.Def.is(h) == True{} : Bool}) -> {Its(Lk.Members.number(Lk.Put{f, i}, ms), h) == Its(ms, h) : G.Obj()}:
  %Equal.sym(Members(), Lk.Members.number(Lk.Put{f, i}, ms), Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), number.is(f, i, ms, o)) : {Its(_, h) == Its(ms, h) : G.Obj()}
  By.bool.of(Cmp.is_eq(Lk.Home.cmp(h, F.H(f))), b => {Its(Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), h) == Its(ms, h) : G.Obj()}, eb => (%O.home.eq(h, F.H(f), E.is.eq(Lk.Home.cmp(h, F.H(f)), eb)) : {Its(Lk.Homes.set(Lk.Member, _, Lk.Member.numbered(Lk.Homes.get(Lk.Member, _, ms), F.U(f), i), ms), h) == Its(ms, h) : G.Obj()}; %Equal.sym(Maybe<&2, Lk.Member>, Lk.Homes.get(Lk.Member, h, Lk.Homes.set(Lk.Member, h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i), ms)), Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i), get.set(Lk.Member, h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i), ms, d)) : {Lk.Member.obj(_) == Its(ms, h) : G.Obj()}; numbered.obj(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i)), eb => (%Equal.sym(Maybe<&2, Lk.Member>, Lk.Homes.get(Lk.Member, h, Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms)), Lk.Homes.get(Lk.Member, h, ms), get.other(Lk.Member, F.H(f), h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms, eb)) : {Lk.Member.obj(_) == Its(ms, h) : G.Obj()}; {==}))

# the number m, when the home o is there; else n
def Got(o: G.Obj(), m: Maybe<&2, U32>, n: U32) -> U32:
  match o:
    case Some{_}:
      Maybe.default(&2, U32, m, n)
    case None{}:
      n

def got.none(o: G.Obj(), -n: U32) -> {Got(o, None{}, n) == n : U32}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

def key.inj(+u: Nat, +v: Nat, +hu: {N.fits(32n, 1n+u) == True{} : Bool}, +hv: {N.fits(32n, 1n+v) == True{} : Bool}, +e: {U32.is_eq(Fn.Key(u), Fn.Key(v)) == True{} : Bool}) -> {u == v : Nat}:
  K.succ.inj(u, v, Equal.trans(Nat, 1n+u, U32.to_nat(U32.from_nat(1n+u)), 1n+v, Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+u)), 1n+u, U321.to.from(1n+u, hu)),
    Equal.trans(Nat, U32.to_nat(U32.from_nat(1n+u)), U32.to_nat(U32.from_nat(1n+v)), 1n+v, Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(1n+u), U32.from_nat(1n+v), Q.eq.of(Fn.Key(u), Fn.Key(v), e)), U321.to.from(1n+v, hv))))

def At(c: Bool, i: U32) -> Maybe<&2, U32>:
  match c:
    case True{}:
      Some{i}
    case False{}:
      None{}

# Many numbers
# ------------

# the last number that the functions ps get for z
def Last(ps: List<&2, Lk.Put>, +z: Lk.Func) -> Maybe<&2, U32>:
  match ps:
    case Nil{}:
      None{}
    case Con{Lk.Put{f, i}, rest}:
      E.First(U32, Last(rest, z), At(Cmp.is_eq(Lk.Func.cmp(z, f)), i))

def Fines(ps: List<&2, Lk.Put>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Lk.Put{f, _}, rest}:
      K.P2(Fine(f), Fines(rest))

def numbers.obj(ps: List<&2, Lk.Put>, +ms: Members(), +h: Nt.Home, +d: {E.Def.is(h) == True{} : Bool}, fs: Fines(ps)) -> {Its(Lk.Members.numbers(ps, ms), h) == Its(ms, h) : G.Obj()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Put{+f, +i}, +rest}:
      (ff, fr) = fs
      (o, _) = ff
      Equal.trans(G.Obj(), Its(Lk.Members.numbers(rest, Lk.Members.number(Lk.Put{f, i}, ms)), h), Its(Lk.Members.number(Lk.Put{f, i}, ms), h), Its(ms, h), numbers.obj(rest, Lk.Members.number(Lk.Put{f, i}, ms), h, d, fr), number.obj(f, i, ms, h, o, d))

# FACT: the number of a function after some new numbers
def numbers.num(ps: List<&2, Lk.Put>, +ms: Members(), +h: Nt.Home, +u: Nat, +b0: Ob.Body, +d: {E.Def.is(h) == True{} : Bool}, +hu: {N.fits(32n, 1n+u) == True{} : Bool}, fs: Fines(ps)) ->
  {Num(Lk.Members.numbers(ps, ms), h, u) == Got(Its(ms, h), Last(ps, F.Fn(h, u, b0)), Num(ms, h, u)) : U32}:
  match ps:
    case Nil{}:
      Equal.sym(U32, Got(Its(ms, h), None{}, Num(ms, h, u)), Num(ms, h, u), got.none(Its(ms, h), Num(ms, h, u)))
    case Con{Lk.Put{+f, +i}, +rest}:
      (+ff, fr) = fs
      +m1 = Lk.Members.number(Lk.Put{f, i}, ms)
      +a = At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i)
      Equal.trans(U32, Num(Lk.Members.numbers(rest, m1), h, u), Got(Its(m1, h), Last(rest, F.Fn(h, u, b0)), Num(m1, h, u)), Got(Its(ms, h), E.First(U32, Last(rest, F.Fn(h, u, b0)), a), Num(ms, h, u)),
        numbers.num(rest, m1, h, u, b0, d, hu, fr),
        (%Equal.sym(U32, Num(m1, h, u), Got(Its(ms, h), a, Num(ms, h, u)), {\{Tuple: +o => +hf => (%Equal.sym(Members(), Lk.Members.number(Lk.Put{f, i}, ms), Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), number.is(f, i, ms, o)) : {Num(_, h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}; By.bool.of(Cmp.is_eq(Lk.Home.cmp(h, F.H(f))), b => {Num(Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}, +eb => (+e = O.home.eq(h, F.H(f), E.is.eq(Lk.Home.cmp(h, F.H(f)), eb)); %e : {Num(Lk.Homes.set(Lk.Member, _, Lk.Member.numbered(Lk.Homes.get(Lk.Member, _, ms), F.U(f), i), ms), h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}; %Equal.sym(Maybe<&2, Lk.Member>, Lk.Homes.get(Lk.Member, h, Lk.Homes.set(Lk.Member, h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i), ms)), Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i), get.set(Lk.Member, h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i), ms, d)) : {Ob.Fns.at(Lk.Member.fns(_), u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}; %Equal.sym(Bool, Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), Nat.is_eq(u, F.U(f)), (%Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, o)) : {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), _)) == Nat.is_eq(u, F.U(f)) : Bool}; %e : {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), F.Fn(_, F.U(f), F.B(f)))) == Nat.is_eq(u, F.U(f)) : Bool}; By.bool.of(Nat.is_eq(u, F.U(f)), c => {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), F.Fn(h, F.U(f), F.B(f)))) == c : Bool}, ec => (%K.eq.nat(u, F.U(f), ec) : {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), F.Fn(h, _, F.B(f)))) == True{} : Bool}; %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(h, u, b0), F.Fn(h, u, F.B(f))), EQ{}, F.fn.refl(h, u, b0, F.B(f))) : {Cmp.is_eq(_) == True{} : Bool}; {==}), ec => E.ne.u(F.Fn(h, u, b0), F.Fn(h, F.U(f), F.B(f)), ec)))) : {Ob.Fns.at(Lk.Member.fns(Lk.Member.numbered(Lk.Homes.get(Lk.Member, h, ms), F.U(f), i)), u) == Got(Its(ms, h), At(_, i), Num(ms, h, u)) : U32}; {\{None: _ => ec2 => {==}; \{Some: \{Lk.Member: _ => +ns => \{True: ec2 => (%Equal.sym(Nat, u, F.U(f), K.eq.nat(u, F.U(f), ec2)) : {Ob.Fns.at(Lk.Fns.set(ns, F.U(f), i), _) == i : U32}; Fn.set.same(ns, F.U(f), i, hf)); \{False: ec2 => Fn.set.other(ns, F.U(f), u, i, E.not.by(U32.is_eq(Fn.Key(F.U(f)), Fn.Key(u)), +e2 => (%K.eq.refl(F.U(f)) : {_ == False{} : Bool}; (%Equal.sym(Nat, F.U(f), u, key.inj(F.U(f), u, hf, hu, e2)) : {Nat.is_eq(_, F.U(f)) == False{} : Bool}; ec2) : {Nat.is_eq(F.U(f), F.U(f)) == False{} : Bool}))); \{}}}; \{}}; \{}}} : @m2: Maybe<&2, Lk.Member> -> @c2: Bool -> @ec2: {Nat.is_eq(u, F.U(f)) == c2 : Bool} -> {Ob.Fns.at(Lk.Member.fns(Lk.Member.numbered(m2, F.U(f), i)), u) == Got(Lk.Member.obj(m2), At(c2, i), Ob.Fns.at(Lk.Member.fns(m2), u)) : U32}}(Lk.Homes.get(Lk.Member, h, ms), Nat.is_eq(u, F.U(f)), {==})), +eb => (%Equal.sym(Maybe<&2, Lk.Member>, Lk.Homes.get(Lk.Member, h, Lk.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms)), Lk.Homes.get(Lk.Member, h, ms), get.other(Lk.Member, F.H(f), h, Lk.Member.numbered(Lk.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms, eb)) : {Ob.Fns.at(Lk.Member.fns(_), u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}; %Equal.sym(Bool, Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), False{}, E.ne.h(F.Fn(h, u, b0), f, eb)) : {Num(ms, h, u) == Got(Its(ms, h), At(_, i), Num(ms, h, u)) : U32}; Equal.sym(U32, Got(Its(ms, h), None{}, Num(ms, h, u)), Num(ms, h, u), got.none(Its(ms, h), Num(ms, h, u)))))); \{}} : @ff2: Fine(f) -> {Num(Lk.Members.number(Lk.Put{f, i}, ms), h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}}(ff)) : {Got(Its(m1, h), Last(rest, F.Fn(h, u, b0)), _) == Got(Its(ms, h), E.First(U32, Last(rest, F.Fn(h, u, b0)), a), Num(ms, h, u)) : U32};
         %Equal.sym(G.Obj(), Its(m1, h), Its(ms, h), number.obj(f, i, ms, h, K.p2.fst(F.Own(f), {N.fits(32n, 1n+F.U(f)) == True{} : Bool}, ff), d)) : {Got(_, Last(rest, F.Fn(h, u, b0)), Got(Its(ms, h), a, Num(ms, h, u))) == Got(Its(ms, h), E.First(U32, Last(rest, F.Fn(h, u, b0)), a), Num(ms, h, u)) : U32};
         {\{Some: _ => \{Some: _ => {==}; \{None: {==}; \{}}}; \{None: _ => {==}; \{}}} : @o2: G.Obj() -> @m3: Maybe<&2, U32> -> {Got(o2, m3, Got(o2, a, Num(ms, h, u))) == Got(o2, E.First(U32, m3, a), Num(ms, h, u)) : U32}}(Its(ms, h), Last(rest, F.Fn(h, u, b0)))))
