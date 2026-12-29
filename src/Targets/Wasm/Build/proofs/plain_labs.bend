# Build: few labels are not the first with their bits
# ===================================================
#
# These labels are in their order, so all of them are different; and each one is a name that
# an object of the program uses. So there are at most as many as the uses.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Names/impl.bend as Nm
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/num_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ../../Link/proofs/num_edit.bend as E
import ../../../shared/proofs/label_cells.bend as La
import ../../Link/proofs/num_first.bend as Fi
import ./status_code.bend as Sc
import ./status_labs.bend as Sb
import ../../../../Shared/proofs/order.bend as Ord

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Len(ks: La.Names()) -> Nat:
  List.length(&2, La.Name(), ks)

# each of xs is one of ys
def Within(xs: La.Names(), +ys: La.Names()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{k, rest}:
      K.P2({La.Mem(ys, k) == True{} : Bool}, Within(rest, ys))

# Different names
# ---------------

def Less.if(b: Bool, y: La.Name(), rest: La.Names(), more: Unit -> La.Names()) -> La.Names():
  match b:
    case True{}:
      rest
    case False{}:
      Con{y, more(Unit{})}

# ys without the first one that is k
def Less(ys: La.Names(), +k: La.Name()) -> La.Names():
  match ys:
    case Nil{}:
      Nil{}
    case Con{+y, +rest}:
      Less.if(Cmp.is_eq(Lb.Name.cmp(k, y)), y, rest, u => Less(rest, k))

def or.map(a: Bool, -b: Bool, -c: Bool, h: {Bool.or(a, b) == True{} : Bool}, f: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def less.len.if(b: Bool, +y: La.Name(), +rest: La.Names(), +more: La.Names(), -m: Bool, h: {Bool.or(b, m) == True{} : Bool}, ih: {m == True{} : Bool} -> {Nat.is_le(1n+Len(more), Len(rest)) == True{} : Bool}) -> {Nat.is_le(1n+Len(Less.if(b, y, rest, u => more)), 1n+Len(rest)) == True{} : Bool}:
  match b:
    case True{}:
      K.le.refl(1n+Len(rest))
    case False{}:
      ih(h)

def less.len(ys: La.Names(), +k: La.Name(), h: {La.Mem(ys, k) == True{} : Bool}) -> {Nat.is_le(1n+Len(Less(ys, k)), Len(ys)) == True{} : Bool}:
  match ys:
    case Nil{}:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case Con{+y, +rest}:
      less.len.if(Cmp.is_eq(Lb.Name.cmp(k, y)), y, rest, Less(rest, k), La.Mem(rest, k), h, q => less.len(rest, k, q))

def ne(+k: La.Name(), +j: La.Name(), h: {Lb.Name.cmp(k, j) == LT{} : Cmp}) -> {Cmp.is_eq(Lb.Name.cmp(j, k)) == False{} : Bool}:
  %Equal.sym(Cmp, Lb.Name.cmp(j, k), Ord.flip(Lb.Name.cmp(k, j)), La.name.flip(k, j)) : {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Cmp, Lb.Name.cmp(k, j), LT{}, h) : {Cmp.is_eq(Ord.flip(_)) == False{} : Bool}
  {==}

def less.here.if(b: Bool, +y: La.Name(), +rest: La.Names(), +more: La.Names(), +k: La.Name(), +j: La.Name(), eb: {Cmp.is_eq(Lb.Name.cmp(k, y)) == b : Bool}, ne: {Cmp.is_eq(Lb.Name.cmp(j, k)) == False{} : Bool}, h: {Bool.or(Cmp.is_eq(Lb.Name.cmp(j, y)), La.Mem(rest, j)) == True{} : Bool},
  ih: {La.Mem(rest, j) == True{} : Bool} -> {La.Mem(more, j) == True{} : Bool}) -> {La.Mem(Less.if(b, y, rest, u => more), j) == True{} : Bool}:
  match b:
    case True{}:
      (%ne : {Bool.or(_, La.Mem(rest, j)) == True{} : Bool};
        (%Equal.sym(Cmp, Lb.Name.cmp(j, k), Lb.Name.cmp(j, y), La.name.same(k, y, j, E.is.eq(Lb.Name.cmp(k, y), eb))) : {Bool.or(Cmp.is_eq(_), La.Mem(rest, j)) == True{} : Bool}; h))
    case False{}:
      or.map(Cmp.is_eq(Lb.Name.cmp(j, y)), La.Mem(rest, j), La.Mem(more, j), h, ih)

def less.here(ys: La.Names(), +k: La.Name(), +j: La.Name(), +n: {Cmp.is_eq(Lb.Name.cmp(j, k)) == False{} : Bool}, h: {La.Mem(ys, j) == True{} : Bool}) -> {La.Mem(Less(ys, k), j) == True{} : Bool}:
  match ys:
    case Nil{}:
      h
    case Con{+y, +rest}:
      less.here.if(Cmp.is_eq(Lb.Name.cmp(k, y)), y, rest, Less(rest, k), k, j, {==}, n, h, q => less.here(rest, k, j, n, q))

def less.all(xs: La.Names(), +ys: La.Names(), +k: La.Name(), l: S.All(La.Name(), xs, j => {Lb.Name.cmp(k, j) == LT{} : Cmp}), h: Within(xs, ys)) -> Within(xs, Less(ys, k)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (lj, lr) = l
      (hj, hr) = h
      (less.here(ys, k, j, ne(k, j, lj), hj), less.all(rest, ys, k, lr, hr))

# names in their order are at most as many as the names that they are among
def pigeon(xs: La.Names(), +ys: La.Names(), o: La.Ord(xs), h: Within(xs, ys)) -> {Nat.is_le(Len(xs), Len(ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Li.le.zero(Len(ys))
    case Con{+k, +rest}:
      (lo, +or) = o
      (hk, hr) = h
      Li.lin([Len(rest), Len(Less(ys, k)), Len(ys)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{2n}, {==}, (pigeon(rest, Less(ys, k), or, less.all(rest, ys, k, S.lows(~La.Name(), ~Lb.Name.cmp, ~La.name.trans, rest, k, lo, or), hr)), (less.len(ys, k, hk), {==})))

# Names in use
# ------------

def count.if(c: Cmp, -a: Nat, -m: Nat, -n: Nat, -b: Bool, e: {La.Pick(c, a, m) == 1n+n : Nat}, ih: {m == 1n+n : Nat} -> {b == True{} : Bool}) -> {Bool.or(Cmp.is_eq(c), b) == True{} : Bool}:
  match c:
    case LT{}:
      ih(e)
    case EQ{}:
      {==}
    case GT{}:
      ih(e)

def zero.succ(-G: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, e))

def count.here(os: La.Ops(), +k: La.Name(), +n: Nat, e: {La.Count(os, k) == 1n+n : Nat}) -> {La.Mem(La.Of(os), k) == True{} : Bool}:
  match os:
    case Nil{}:
      zero.succ({False{} == True{} : Bool}, n, e)
    case Con{+o, +rest}:
      +m = La.Count(rest, k)
      count.if(Lb.Name.cmp(k, La.Op.name(o)), La.After(o, m), m, n, La.Mem(La.Of(rest), k), e, q => count.here(rest, k, n, q))

def seen.here(n: Nat, +os: La.Ops(), +k: La.Name(), e: {La.Count(os, k) == n : Nat}, h: {Maybe.is_some(&2, Lb.Use, La.Seen(k, n)) == True{} : Bool}) -> {La.Mem(La.Of(os), k) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({La.Mem(La.Of(os), k) == True{} : Bool}, h)
    case 1n++p:
      count.here(os, k, p, e)

def look.if(b: Bool, +us: La.Uses(), +k: La.Name(), +j: La.Name(), +n: Nat, eb: {Cmp.is_eq(Lb.Name.cmp(k, j)) == b : Bool}, -m: Bool, h: {Bool.or(b, m) == True{} : Bool}, a: S.Has(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{j, n}), ih: {m == True{} : Bool} -> {Maybe.is_some(&2, Lb.Use, La.Look(us, k)) == True{} : Bool}) ->
  {Maybe.is_some(&2, Lb.Use, La.Look(us, k)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(La.Name(), k, j, O.name.eq(k, j, E.is.eq(Lb.Name.cmp(k, j), eb))) : {Maybe.is_some(&2, Lb.Use, La.Look(us, _)) == True{} : Bool}
      %La.look.any(us, j, n) : {Maybe.is_some(&2, Lb.Use, _) == True{} : Bool}
      %Equal.sym(Maybe<&2, Lb.Use>, Lb.Sorted.find(~Lb.Use, ~Lb.Use.cmp, us, Lb.Use{j, n}), Some{Lb.Use{j, n}}, a) : {Maybe.is_some(&2, Lb.Use, _) == True{} : Bool}
      {==}
    case False{}:
      ih(h)

# one finds each name of the uses us
def look(zs: La.Uses(), +us: La.Uses(), +k: La.Name(), h: {La.Mem(Lb.Uses.names(zs), k) == True{} : Bool}, a: S.All(Lb.Use, zs, x => S.Has(~Lb.Use, ~Lb.Use.cmp, us, x))) -> {Maybe.is_some(&2, Lb.Use, La.Look(us, k)) == True{} : Bool}:
  match zs:
    case Nil{}:
      K.ff({Maybe.is_some(&2, Lb.Use, La.Look(us, k)) == True{} : Bool}, h)
    case Con{Lb.Use{+j, +n}, +rest}:
      (a1, ar) = a
      look.if(Cmp.is_eq(Lb.Name.cmp(k, j)), us, k, j, n, {==}, La.Mem(Lb.Uses.names(rest), k), h, a1, q => look(rest, us, k, q, ar))

def or.right(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) :
    {Bool.or(a, _) == True{} : Bool}
  K.or.t(a)

def rest.names(us: La.Uses(), +k: La.Name(), h: {La.Mem(Lb.Uses.rest(us), k) == True{} : Bool}) -> {La.Mem(Lb.Uses.names(us), k) == True{} : Bool}:
  match us:
    case Nil{}:
      h
    case Con{Lb.Use{+j, _}, +rest}:
      or.right(Cmp.is_eq(Lb.Name.cmp(k, j)), La.Mem(Lb.Uses.names(rest), k), h)

def late.here(+os: La.Ops(), +k: La.Name(), h: {La.Late(La.Run(os), k) == True{} : Bool}) -> {La.Mem(La.Of(os), k) == True{} : Bool}:
  +us = Lb.Labels.at(La.Run(os), La.Cell(k))
  seen.here(La.Count(os, k), os, k, {==}, (%La.at.find(os, k) : {Maybe.is_some(&2, Lb.Use, _) == True{} : Bool};
    look(us, us, k, rest.names(us, k, h), S.self.all(~Lb.Use, ~Lb.Use.cmp, ~La.use.flip, ~La.use.trans, ~La.use.refl, us, La.at.is(os, La.Cell(k))))))

def also.true(b: Bool, -k: La.Name(), e: {La.Also(b, k, None{}) == Some{k} : Maybe<&2, La.Name()>}) -> {b == True{} : Bool}:
  match b:
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, La.Name()> -> Type}(_); Unit{}) : Empty})
    case True{}:
      {==}

def others.here(js: La.Names(), +os: La.Ops(), h: S.All(La.Name(), js, k => S.Has(~La.Name(), ~Lb.Name.cmp, Lb.Labels.others(La.Run(os)), k))) -> Within(js, La.Of(os)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (hk, hr) = h
      (late.here(os, k, also.true(La.Late(La.Run(os), k), k, (%La.others.find(os, k) : {_ == Some{k} : Maybe<&2, La.Name()>}; hk))), others.here(rest, os, hr))

def of.len(os: La.Ops()) -> {Len(La.Of(os)) == List.length(&2, La.Op, os) : Nat}:
  match os:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %of.len(tail) :
        {Len(La.Of(head <> tail)) == 1n+_ : Nat}
      {==}

# FACT: n operations give at most n labels that are not the first with their bits
def linear(+os: La.Ops()) -> {Nat.is_le(Len(Lb.Labels.others(La.Run(os))), List.length(&2, La.Op, os)) == True{} : Bool}:
  +js = Lb.Labels.others(La.Run(os))
  %of.len(os) : {Nat.is_le(Len(js), _) == True{} : Bool}
  pigeon(js, La.Of(os), La.others.is(os), others.here(js, os, S.self.all(~La.Name(), ~Lb.Name.cmp, ~La.name.flip, ~La.name.trans, ~La.name.refl, js, La.others.is(os))))

# The objects of a program
# ------------------------

# how many labels they name
def Labs(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Nb.Part{_, o}, rest}:
      Nat.add(Sc.Trie.count(Ob.Place, Lk.Obj.labels(o)), Labs(rest))

def parts.len(ps: List<&2, Nb.Part>, +r: La.Ops()) -> {Nat.is_le(List.length(&2, La.Op, Fi.Parts.ops(ps, r)), Nat.add(Labs(ps), List.length(&2, La.Op, r))) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.le.refl(List.length(&2, La.Op, r))
    case Con{Nb.Part{_, +o}, +rest}:
      +t = Lk.Obj.labels(o)
      +c = Sc.Trie.count(Ob.Place, t)
      +n = List.length(&2, La.Op, r)
      +x = List.length(&2, La.Op, Fi.Parts.ops(rest, La.More(Ob.Place, t, r)))
      Li.lin([x, Labs(rest), c, n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}, {==}, ((%Sb.ops.len(t, r) : {Nat.is_le(x, Nat.add(Labs(rest), _)) == True{} : Bool}; parts.len(rest, La.More(Ob.Place, t, r))), {==}))

# FACT: a program with the runtime rt and the parts ps
def others(+rt: Ob.Obj, +ps: List<&2, Nb.Part>) -> {Nat.is_le(Len(Lb.Labels.others(Lk.Linked.labels(Nb.Parts.linked(rt, ps)))), Nat.add(Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)), Labs(ps))) == True{} : Bool}:
  +os = Fi.Program.ops(rt, ps)
  +t = Lk.Obj.labels(rt)
  +c = Sc.Trie.count(Ob.Place, t)
  +q = Fi.Parts.ops(ps, Nil{})
  +x = Len(Lb.Labels.others(La.Run(os)))
  %Equal.sym(Lb.Labels, Lk.Linked.labels(Nb.Parts.linked(rt, ps)), La.Run(os), Fi.first.labels(rt, ps)) : {Nat.is_le(Len(Lb.Labels.others(_)), Nat.add(c, Labs(ps))) == True{} : Bool}
  Li.lin([x, c, List.length(&2, La.Op, q), Labs(ps)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, ((%Sb.ops.len(t, q) : {Nat.is_le(x, _) == True{} : Bool}; linear(os)), (parts.len(ps, Nil{}), {==})))
