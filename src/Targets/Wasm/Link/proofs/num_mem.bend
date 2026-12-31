# Link: the members of a program
# ==============================
#
# What the maps from the homes say after a change (get.set, get.other), and what the new
# numbers of some functions change (numbers.num, numbers.obj).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/home_order.bend as O
import ./num_func.bend as F
import ./num_edit.bend as E
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/label_names.bend as Ln

# Homes
# -----

def Apart(+h: Nt.Home, +i: Nt.Home) -> Data:
  {Cmp.is_eq(Hm.Home.cmp(h, i)) == False{} : Bool}

def get.set(-V: Data, h: Nt.Home, +m: Maybe<&2, V>, ms: Hm.Homes<V>, d: {E.Def.is(h) == True{} : Bool}) -> {Hm.Homes.get(V, h, Hm.Homes.set(V, h, m, ms)) == m : Maybe<&2, V>}:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, _, _}:
      Np.get.same(V, k, m, cs)
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{_, +vs, _}:
      Np.get.same(V, k, m, vs)
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{_, _, +ts}:
      Np.get.same(V, k, m, ts)
    case Nt.Home.rt{} _:
      K.ff({Hm.Homes.get(V, Nt.Home.rt{}, Hm.Homes.set(V, Nt.Home.rt{}, m, ms)) == m : Maybe<&2, V>}, d)

def name.apart(+j: Ln.Name(), +k: Ln.Name(), +r: Cmp, h: {Cmp.is_eq(Ord.Cmp.or(Lb.Name.cmp(j, k), u => r)) == False{} : Bool}, e: {r == EQ{} : Cmp}) -> {Sd.Name.is_eq(k, j) == False{} : Bool}:
  E.not.by(Sd.Name.is_eq(k, j), g => (%h : {True{} == _ : Bool};
    (%Np.name.eq(k, j, g) : {True{} == Cmp.is_eq(Ord.Cmp.or(Lb.Name.cmp(_, k), u => r)) : Bool};
     %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, Ln.name.refl(k)) : {True{} == Cmp.is_eq(Ord.Cmp.or(_, u => r)) : Bool};
     %Equal.sym(Cmp, r, EQ{}, e) : {True{} == Cmp.is_eq(_) : Bool}; {==}) : {True{} == Cmp.is_eq(Ord.Cmp.or(Lb.Name.cmp(j, k), u => r)) : Bool}))

# the home i, when h changes
def get.other(-V: Data, h: Nt.Home, i: Nt.Home, +m: Maybe<&2, V>, ms: Hm.Homes<V>, +a: Apart(i, h)) -> {Hm.Homes.get(V, i, Hm.Homes.set(V, h, m, ms)) == Hm.Homes.get(V, i, ms) : Maybe<&2, V>}:
  match h i ms:
    case Nt.Home.rt{} _ _:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.rt{} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Hm.Homes{+cs, _, _}:
      Np.get.other(V, j, k, m, cs, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Hm.Homes{_, +vs, _}:
      Np.get.other(V, j, k, m, vs, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.tree{}, +j} Hm.Homes{_, _, +ts}:
      Np.get.other(V, j, k, m, ts, Np.name.sym(k, j, name.apart(j, k, EQ{}, a, {==})))
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.call{}, +j} Hm.Homes{_, _, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, +k} Nt.Home.def{Nt.Side.value{}, +j} Hm.Homes{_, _, _}:
      {==}

# One number
# ----------

def Members() -> Data:
  Hm.Homes<Lk.Member>

def number.node(has: Bool, zero: Bool, -i: U32, -l: Ln.Name(), +m: Maybe<&2, Lk.Member>, -lo: Nm.Trie<Lk.Member>, -hi: Nm.Trie<Lk.Member>, -u: Nat, -n: U32, -b: U32, -h: U32, -k: Ln.Name(),
  el: {Lk.Trie.number(lo, b, h, k, u, n) == Nm.Trie.put(Lk.Member, lo, b, h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, lo, b, h, k), u, n)) : Nm.Trie<Lk.Member>},
  eh: {Lk.Trie.number(hi, b, h, k, u, n) == Nm.Trie.put(Lk.Member, hi, b, h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, hi, b, h, k), u, n)) : Nm.Trie<Lk.Member>}) ->
  {Nm.Put.if(Lk.Member, has, zero, x => Nm.Trie.node{i, l, Lk.Member.numbered(m, u, n), lo, hi}, x => Nm.Trie.node{i, l, m, Lk.Trie.number(lo, b, h, k, u, n), hi}, x => Nm.Trie.node{i, l, m, lo, Lk.Trie.number(hi, b, h, k, u, n)}) ==
    Nm.Put.if(Lk.Member, has, zero, x => Nm.Trie.node{i, l, Lk.Member.numbered(Nm.Find.if(Lk.Member, has, zero, m, y => Nm.Trie.find(Lk.Member, lo, b, h, k), y => Nm.Trie.find(Lk.Member, hi, b, h, k)), u, n), lo, hi},
      x => Nm.Trie.node{i, l, m, Nm.Trie.put(Lk.Member, lo, b, h, k, Lk.Member.numbered(Nm.Find.if(Lk.Member, has, zero, m, y => Nm.Trie.find(Lk.Member, lo, b, h, k), y => Nm.Trie.find(Lk.Member, hi, b, h, k)), u, n)), hi},
      x => Nm.Trie.node{i, l, m, lo, Nm.Trie.put(Lk.Member, hi, b, h, k, Lk.Member.numbered(Nm.Find.if(Lk.Member, has, zero, m, y => Nm.Trie.find(Lk.Member, lo, b, h, k), y => Nm.Trie.find(Lk.Member, hi, b, h, k)), u, n))}) : Nm.Trie<Lk.Member>}:
  match has zero:
    case True{} _:
      {==}
    case False{} True{}:
      Equal.cong(Nm.Trie<Lk.Member>, Nm.Trie<Lk.Member>, t => Nm.Trie.node{i, l, m, t, hi}, Lk.Trie.number(lo, b, h, k, u, n), Nm.Trie.put(Lk.Member, lo, b, h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, lo, b, h, k), u, n)), el)
    case False{} False{}:
      Equal.cong(Nm.Trie<Lk.Member>, Nm.Trie<Lk.Member>, t => Nm.Trie.node{i, l, m, lo, t}, Lk.Trie.number(hi, b, h, k, u, n), Nm.Trie.put(Lk.Member, hi, b, h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, hi, b, h, k), u, n)), eh)

# a number is put in place of what one finds
def trie.number(t: Nm.Trie<Lk.Member>, +b: U32, +h: U32, +k: Ln.Name(), +u: Nat, +n: U32) -> {Lk.Trie.number(t, b, h, k, u, n) == Nm.Trie.put(Lk.Member, t, b, h, k, Lk.Member.numbered(Nm.Trie.find(Lk.Member, t, b, h, k), u, n)) : Nm.Trie<Lk.Member>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +l, +m, +lo, +hi}:
      number.node(Nm.Node.has(i, l, h, k), Nm.Bit.is_zero(b), i, l, m, lo, hi, u, n, U32.shr(b), h, k, trie.number(lo, U32.shr(b), h, k, u, n), trie.number(hi, U32.shr(b), h, k, u, n))

def homes.number(h: Nt.Home, +u: Nat, +n: U32, ms: Members()) -> {Lk.Homes.number(h, Lk.Home.hash(h), u, n, ms) == Hm.Homes.set(Lk.Member, h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), u, n), ms) : Members()}:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, +vs, +ts}:
      Equal.cong(Nm.Trie<Lk.Member>, Members(), t => Hm.Homes{t, vs, ts}, Lk.Trie.number(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n), Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(Nm.Trie.get(Lk.Member, k, cs), u, n), cs), 
        Np.to.get(Lk.Member, m => {Lk.Trie.number(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n) == Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(m, u, n), cs) : Nm.Trie<Lk.Member>}, k, cs, trie.number(cs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n)))
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{+cs, +vs, +ts}:
      Equal.cong(Nm.Trie<Lk.Member>, Members(), t => Hm.Homes{cs, t, ts}, Lk.Trie.number(vs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n), Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(Nm.Trie.get(Lk.Member, k, vs), u, n), vs), 
        Np.to.get(Lk.Member, m => {Lk.Trie.number(vs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n) == Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(m, u, n), vs) : Nm.Trie<Lk.Member>}, k, vs, trie.number(vs, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n)))
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{+cs, +vs, +ts}:
      Equal.cong(Nm.Trie<Lk.Member>, Members(), t => Hm.Homes{cs, vs, t}, Lk.Trie.number(ts, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n), Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(Nm.Trie.get(Lk.Member, k, ts), u, n), ts), 
        Np.to.get(Lk.Member, m => {Lk.Trie.number(ts, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n) == Nm.Trie.set(Lk.Member, k, Lk.Member.numbered(m, u, n), ts) : Nm.Trie<Lk.Member>}, k, ts, trie.number(ts, Nm.Name.hash(k), Nm.Name.hash(k), k, u, n)))
    case Nt.Home.rt{} _:
      {==}

# The numbers of some functions
# -----------------------------

def Its(+ms: Members(), +h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Lk.Member.obj(Hm.Homes.get(Lk.Member, h, ms))

def Num(+ms: Members(), +h: Nt.Home, +u: Nat) -> U32:
  Ob.Fns.at(Lk.Member.fns(Hm.Homes.get(Lk.Member, h, ms)), u)

# a function with a number that fits
def Fine(+f: Lk.Func) -> Data:
  K.P2(F.Own(f), {N.fits(Nu.n32(), F.U(f)) == True{} : Bool})

def number.is(f: Lk.Func, +i: U32, +ms: Members(), o: F.Own(f)) -> {Lk.Members.number(Lk.Put{f, i}, ms) == Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms) : Members()}:
  match f:
    case Lk.Func{+x, +h, +u, +a, +ds, +m, +w, +b}:
      %Equal.sym(Lk.Func, Lk.Func{x, h, u, a, ds, m, w, b}, F.Fn(h, u, b), o) : {Lk.Members.number(Lk.Put{_, i}, ms) == Hm.Homes.set(Lk.Member, h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), u, i), ms) : Members()}
      homes.number(h, u, i, ms)

def numbered.obj(m: Maybe<&2, Lk.Member>, -u: Nat, -i: U32) -> {Lk.Member.obj(Lk.Member.numbered(m, u, i)) == Lk.Member.obj(m) : Maybe<&2, Ob.Obj>}:
  match m:
    case Some{Lk.Member{_, _}}:
      {==}
    case None{}:
      {==}

def number.obj.if(b: Bool, +f: Lk.Func, +i: U32, +ms: Members(), +h: Nt.Home, eb: {Cmp.is_eq(Hm.Home.cmp(h, F.H(f))) == b : Bool}, d: {E.Def.is(h) == True{} : Bool}) ->
  {Its(Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), h) == Its(ms, h) : Maybe<&2, Ob.Obj>}:
  match b:
    case True{}:
      %O.home.eq(h, F.H(f), Wo.is_eq.cmp(Hm.Home.cmp(h, F.H(f)), eb)) : {Its(Hm.Homes.set(Lk.Member, _, Lk.Member.numbered(Hm.Homes.get(Lk.Member, _, ms), F.U(f), i), ms), h) == Its(ms, h) : Maybe<&2, Ob.Obj>}
      %Equal.sym(Maybe<&2, Lk.Member>, Hm.Homes.get(Lk.Member, h, Hm.Homes.set(Lk.Member, h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i), ms)), Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i),
        get.set(Lk.Member, h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i), ms, d)) : {Lk.Member.obj(_) == Its(ms, h) : Maybe<&2, Ob.Obj>}
      numbered.obj(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i)
    case False{}:
      %Equal.sym(Maybe<&2, Lk.Member>, Hm.Homes.get(Lk.Member, h, Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms)), Hm.Homes.get(Lk.Member, h, ms),
        get.other(Lk.Member, F.H(f), h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms, eb)) : {Lk.Member.obj(_) == Its(ms, h) : Maybe<&2, Ob.Obj>}
      {==}

# FACT: a number changes no object
def number.obj(+f: Lk.Func, +i: U32, +ms: Members(), +h: Nt.Home, o: F.Own(f), d: {E.Def.is(h) == True{} : Bool}) -> {Its(Lk.Members.number(Lk.Put{f, i}, ms), h) == Its(ms, h) : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Members(), Lk.Members.number(Lk.Put{f, i}, ms), Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), number.is(f, i, ms, o)) : {Its(_, h) == Its(ms, h) : Maybe<&2, Ob.Obj>}
  number.obj.if(Cmp.is_eq(Hm.Home.cmp(h, F.H(f))), f, i, ms, h, {==}, d)

# the number m, when the home o is there; else n
def Got(o: Maybe<&2, Ob.Obj>, m: Maybe<&2, U32>, n: U32) -> U32:
  match o:
    case Some{_}:
      Maybe.default(&2, U32, m, n)
    case None{}:
      n

def got.none(o: Maybe<&2, Ob.Obj>, -n: U32) -> {Got(o, None{}, n) == n : U32}:
  match o:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the number of a function in the tree of its home
def Key(u: Nat) -> U32:
  U32.from_nat(u)

def key.inj(+u: Nat, +v: Nat, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}, +hv: {N.fits(Nu.n32(), v) == True{} : Bool}, +e: {U32.is_eq(Key(u), Key(v)) == True{} : Bool}) -> {u == v : Nat}:
  Equal.trans(Nat, u, U32.to_nat(Key(u)), v, Equal.sym(Nat, U32.to_nat(Key(u)), u, U321.to.from(u, hu)),
    Equal.trans(Nat, U32.to_nat(Key(u)), U32.to_nat(Key(v)), v, Equal.cong(U32, Nat, x => U32.to_nat(x), Key(u), Key(v), Q.eq.of(Key(u), Key(v), e)), U321.to.from(v, hv)))

def key.ne(+u: Nat, +v: Nat, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}, +hv: {N.fits(Nu.n32(), v) == True{} : Bool}, +ne: {Nat.is_eq(v, u) == False{} : Bool}) -> {U32.is_eq(Key(u), Key(v)) == False{} : Bool}:
  E.not.by(U32.is_eq(Key(u), Key(v)), +e => (%K.eq.refl(u) : {_ == False{} : Bool}; (%Equal.sym(Nat, u, v, key.inj(u, v, hu, hv, e)) : {Nat.is_eq(_, u) == False{} : Bool}; ne) : {Nat.is_eq(u, u) == False{} : Bool}))

def At(c: Bool, i: U32) -> Maybe<&2, U32>:
  match c:
    case True{}:
      Some{i}
    case False{}:
      None{}

# c: whether the function u is v, which gets the number i
def numbered.num(m: Maybe<&2, Lk.Member>, c: Bool, +v: Nat, +u: Nat, +i: U32, +hv: {N.fits(Nu.n32(), v) == True{} : Bool}, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}, ec: {Nat.is_eq(u, v) == c : Bool}) ->
  {Ob.Fns.at(Lk.Member.fns(Lk.Member.numbered(m, v, i)), u) == Got(Lk.Member.obj(m), At(c, i), Ob.Fns.at(Lk.Member.fns(m), u)) : U32}:
  match m c:
    case None{} _:
      {==}
    case Some{Lk.Member{_, +ns}} True{}:
      %Equal.sym(Nat, u, v, K.eq.nat(u, v, ec)) : {Ob.Fns.at(Lk.Fns.set(ns, v, i), _) == i : U32}
      Tp.tree.same(~U32, ~0, ns, Key(v), i)
    case Some{Lk.Member{_, +ns}} False{}:
      Tp.tree.other(~U32, ~0, ns, Key(v), Key(u), i, key.ne(v, u, hv, hu, ec))

def same.num(c: Bool, +h: Nt.Home, +u: Nat, +v: Nat, +a: Ob.Body, +b: Ob.Body, ec: {Nat.is_eq(u, v) == c : Bool}) -> {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, a), F.Fn(h, v, b))) == c : Bool}:
  match c:
    case True{}:
      %K.eq.nat(u, v, ec) : {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, a), F.Fn(h, _, b))) == True{} : Bool}
      %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(h, u, a), F.Fn(h, u, b)), EQ{}, F.fn.refl(h, u, a, b)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}
    case False{}:
      E.ne.u(F.Fn(h, u, a), F.Fn(h, v, b), ec)

# functions of one home are equal when their numbers are
def same.home(+f: Lk.Func, +h: Nt.Home, +u: Nat, +b0: Ob.Body, of: F.Own(f), e: {h == F.H(f) : Nt.Home}) -> {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)) == Nat.is_eq(u, F.U(f)) : Bool}:
  %Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), F.own.eq(f, of)) : {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), _)) == Nat.is_eq(u, F.U(f)) : Bool}
  %e : {Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), F.Fn(_, F.U(f), F.B(f)))) == Nat.is_eq(u, F.U(f)) : Bool}
  same.num(Nat.is_eq(u, F.U(f)), h, u, F.U(f), b0, F.B(f), {==})

def number.num.if(b: Bool, +f: Lk.Func, +i: U32, +ms: Members(), +h: Nt.Home, +u: Nat, +b0: Ob.Body, +eb: {Cmp.is_eq(Hm.Home.cmp(h, F.H(f))) == b : Bool}, d: {E.Def.is(h) == True{} : Bool}, +hf: {N.fits(Nu.n32(), F.U(f)) == True{} : Bool}, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}, +of: F.Own(f)) ->
  {Num(Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}:
  match b:
    case True{}:
      +e = O.home.eq(h, F.H(f), Wo.is_eq.cmp(Hm.Home.cmp(h, F.H(f)), eb))
      %e : {Num(Hm.Homes.set(Lk.Member, _, Lk.Member.numbered(Hm.Homes.get(Lk.Member, _, ms), F.U(f), i), ms), h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}
      %Equal.sym(Maybe<&2, Lk.Member>, Hm.Homes.get(Lk.Member, h, Hm.Homes.set(Lk.Member, h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i), ms)), Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i),
        get.set(Lk.Member, h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i), ms, d)) :
        {Ob.Fns.at(Lk.Member.fns(_), u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}
      %Equal.sym(Bool, Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), Nat.is_eq(u, F.U(f)), same.home(f, h, u, b0, of, e)) :
        {Ob.Fns.at(Lk.Member.fns(Lk.Member.numbered(Hm.Homes.get(Lk.Member, h, ms), F.U(f), i)), u) == Got(Its(ms, h), At(_, i), Num(ms, h, u)) : U32}
      numbered.num(Hm.Homes.get(Lk.Member, h, ms), Nat.is_eq(u, F.U(f)), F.U(f), u, i, hf, hu, {==})
    case False{}:
      %Equal.sym(Maybe<&2, Lk.Member>, Hm.Homes.get(Lk.Member, h, Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms)), Hm.Homes.get(Lk.Member, h, ms),
        get.other(Lk.Member, F.H(f), h, Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms, eb)) :
        {Ob.Fns.at(Lk.Member.fns(_), u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}
      %Equal.sym(Bool, Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), False{}, E.ne.h(F.Fn(h, u, b0), f, eb)) : {Num(ms, h, u) == Got(Its(ms, h), At(_, i), Num(ms, h, u)) : U32}
      Equal.sym(U32, Got(Its(ms, h), None{}, Num(ms, h, u)), Num(ms, h, u), got.none(Its(ms, h), Num(ms, h, u)))

# FACT: the number of a function after one new number
def number.num(+f: Lk.Func, +i: U32, +ms: Members(), +h: Nt.Home, +u: Nat, +b0: Ob.Body, d: {E.Def.is(h) == True{} : Bool}, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}, ff: Fine(f)) ->
  {Num(Lk.Members.number(Lk.Put{f, i}, ms), h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}:
  (+o, +hf) = ff
  %Equal.sym(Members(), Lk.Members.number(Lk.Put{f, i}, ms), Hm.Homes.set(Lk.Member, F.H(f), Lk.Member.numbered(Hm.Homes.get(Lk.Member, F.H(f), ms), F.U(f), i), ms), number.is(f, i, ms, o)) :
    {Num(_, h, u) == Got(Its(ms, h), At(Cmp.is_eq(Lk.Func.cmp(F.Fn(h, u, b0), f)), i), Num(ms, h, u)) : U32}
  number.num.if(Cmp.is_eq(Hm.Home.cmp(h, F.H(f))), f, i, ms, h, u, b0, {==}, d, hf, hu, o)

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

def got.got(o: Maybe<&2, Ob.Obj>, m: Maybe<&2, U32>, -a: Maybe<&2, U32>, -n: U32) -> {Got(o, m, Got(o, a, n)) == Got(o, E.First(U32, m, a), n) : U32}:
  match o m:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def numbers.obj(ps: List<&2, Lk.Put>, +ms: Members(), +h: Nt.Home, +d: {E.Def.is(h) == True{} : Bool}, fs: Fines(ps)) -> {Its(Lk.Members.numbers(ps, ms), h) == Its(ms, h) : Maybe<&2, Ob.Obj>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Put{+f, +i}, +rest}:
      (ff, fr) = fs
      (o, _) = ff
      Equal.trans(Maybe<&2, Ob.Obj>, Its(Lk.Members.numbers(rest, Lk.Members.number(Lk.Put{f, i}, ms)), h), Its(Lk.Members.number(Lk.Put{f, i}, ms), h), Its(ms, h), numbers.obj(rest, Lk.Members.number(Lk.Put{f, i}, ms), h, d, fr), number.obj(f, i, ms, h, o, d))

# FACT: the number of a function after some new numbers
def numbers.num(ps: List<&2, Lk.Put>, +ms: Members(), +h: Nt.Home, +u: Nat, +b0: Ob.Body, +d: {E.Def.is(h) == True{} : Bool}, +hu: {N.fits(Nu.n32(), u) == True{} : Bool}, fs: Fines(ps)) ->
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
        (%Equal.sym(U32, Num(m1, h, u), Got(Its(ms, h), a, Num(ms, h, u)), number.num(f, i, ms, h, u, b0, d, hu, ff)) : {Got(Its(m1, h), Last(rest, F.Fn(h, u, b0)), _) == Got(Its(ms, h), E.First(U32, Last(rest, F.Fn(h, u, b0)), a), Num(ms, h, u)) : U32};
         %Equal.sym(Maybe<&2, Ob.Obj>, Its(m1, h), Its(ms, h), number.obj(f, i, ms, h, K.p2.fst(F.Own(f), {N.fits(Nu.n32(), F.U(f)) == True{} : Bool}, ff), d)) : {Got(_, Last(rest, F.Fn(h, u, b0)), Got(Its(ms, h), a, Num(ms, h, u))) == Got(Its(ms, h), E.First(U32, Last(rest, F.Fn(h, u, b0)), a), Num(ms, h, u)) : U32};
         got.got(Its(ms, h), Last(rest, F.Fn(h, u, b0)), a, Num(ms, h, u))))
