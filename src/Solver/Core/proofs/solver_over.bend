import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ./solver_check.bend as Ck
import ./solver_out.bend as O
import ./solver_reach.bend as Re
import ./solver_shelf.bend as Sf
import ./term_refs.bend as Tr
import ./ctx.bend as Ctx
import ../../../Shared/proofs/bools.bend as Bo

# The names that rest on a hole
# =============================
#
# r: names whose defs name only names of r, and no one of them is open. Then V.Open.over has no one of them.

def Refs() -> Data:
  Nm.Trie<Ctx.Names()>

# no name of r is marked
def Off(r: Ctx.Names(), +s: Ctx.Marks()) -> Data:
  match r:
    case Nil{}: Unit
    case Con{k, rest}: Sigma<&2, &2, Bo.False(Y.Marks.has(k, s)), _ => Off(rest, s)>

def off_if(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +s: Ctx.Marks(), +rest: Ctx.Names(), e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: Bo.False(Y.Marks.has(j, s)), h: Bo.True(Bool.or(b, Th.Names.has(rest, k))), go: Bo.True(Th.Names.has(rest, k)) -> Bo.False(Y.Marks.has(k, s))) -> Bo.False(Y.Marks.has(k, s)):
  match b:
    case True{}: %Np.name.eq(j, k, e) : Bo.False(Y.Marks.has(_, s)); hj
    case False{}: go(h)

def off_at(r: Ctx.Names(), +s: Ctx.Marks(), +k: Ctx.Name(), +o: Off(r, s), h: Bo.True(Th.Names.has(r, k))) -> Bo.False(Y.Marks.has(k, s)):
  match r o:
    case Nil{} _: K.ff(Bo.False(Y.Marks.has(k, s)), h)
    case Con{+j, +rest} Tuple{a, +b}: off_if(Sd.Name.is_eq(j, k), j, k, s, rest, {==}, a, h, y => off_at(rest, s, k, b, y))

def meet_no(ks: Ctx.Names(), +r: Ctx.Names(), +s: Ctx.Marks(), +o: Off(r, s), +h: O.In(ks, r)) -> Bo.False(Y.Names.meet(ks, s)):
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}: %Equal.sym(Bool, Y.Marks.has(k, s), False{}, off_at(r, s, k, o, K.and.l(Th.Names.has(r, k), Th.Names.within(rest, r), h))) : Bo.False(Y.Names.meet.go(rest, _, s)); meet_no(rest, r, s, o, K.and.r(Th.Names.has(r, k), Th.Names.within(rest, r), h))

# a mark for another name changes nothing
def put_other(+j: Ctx.Name(), +k: Ctx.Name(), +s: Ctx.Marks(), e: Bo.False(Sd.Name.is_eq(j, k)), h: Bo.False(Y.Marks.has(j, s))) -> Bo.False(Y.Marks.has(j, Y.Marks.put(k, s))):
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, k, Some{True{}}, s)), Nm.Trie.get(Bool, j, s), Np.get.other(Bool, j, k, Some{True{}}, s, e)) : Bo.False(Maybe.is_some(&2, Bool, _))
  h

def or_no(a: Bool, -b: Bool, h: Bo.False(Bool.or(a, b))) -> Sp.And<Bo.False(a), Bo.False(b)>:
  match a:
    case True{}: K.ft(Sp.And<Bo.False(True{}), Bo.False(b)>, h)
    case False{}: Sp.And{{==}, h}

def off_put_next(+j: Ctx.Name(), +rest: Ctx.Names(), +k: Ctx.Name(), +s: Ctx.Marks(), x: Sp.And<Bo.False(Sd.Name.is_eq(j, k)), Bo.False(Th.Names.has(rest, k))>, hj: Bo.False(Y.Marks.has(j, s)), go: Bo.False(Th.Names.has(rest, k)) -> Off(rest, Y.Marks.put(k, s))) -> Off(Con{j, rest}, Y.Marks.put(k, s)):
  match x:
    case Sp.And{a, b}: (put_other(j, k, s, a, hj), go(b))

def off_put(r: Ctx.Names(), +k: Ctx.Name(), +s: Ctx.Marks(), o: Off(r, s), h: Bo.False(Th.Names.has(r, k))) -> Off(r, Y.Marks.put(k, s)):
  match r o:
    case Nil{} _: Unit{}
    case Con{+j, +rest} Tuple{a, +b}: off_put_next(j, rest, k, s, or_no(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h), a, y => off_put(rest, k, s, b, y))

def off_empty(r: Ctx.Names()) -> Off(r, Nm.Trie.empty{}):
  match r:
    case Nil{}: Unit{}
    case Con{+k, rest}: (Ck.marks_empty(k), off_empty(rest))

# the refs of each name of r are in r
def Inner(ls: Ctx.Names(), +r: Ctx.Names(), +refs: Refs()) -> Data:
  match ls:
    case Nil{}: Unit
    case Con{k, rest}: Sigma<&2, &2, O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)), r), _ => Inner(rest, r, refs)>

def inner_if(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +r: Ctx.Names(), +refs: Refs(), +rest: Ctx.Names(), e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), j, refs)), r), h: Bo.True(Bool.or(b, Th.Names.has(rest, k))), go: Bo.True(Th.Names.has(rest, k)) -> O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)), r)) -> O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)), r):
  match b:
    case True{}: %Np.name.eq(j, k, e) : O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), _, refs)), r); hj
    case False{}: go(h)

def inner_at(ls: Ctx.Names(), +r: Ctx.Names(), +refs: Refs(), +k: Ctx.Name(), +i: Inner(ls, r, refs), h: Bo.True(Th.Names.has(ls, k))) -> O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)), r):
  match ls i:
    case Nil{} _: K.ff(O.In(Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)), r), h)
    case Con{+j, +rest} Tuple{a, +b}: inner_if(Sd.Name.is_eq(j, k), j, k, r, refs, rest, {==}, a, h, y => inner_at(rest, r, refs, k, b, y))

# One pass
# --------

# j is in what is free
def Holds(x: Y.Free, +r: Ctx.Names(), +j: Ctx.Name(), +ks: Ctx.Names()) -> Data:
  match x:
    case Y.Free{free, s, _}: Sp.And<Off(r, s), Bo.True(Bool.or(Th.Names.has(ks, j), Th.Names.has(free, j)))>

def or_move(a: Bool, b: Bool, -c: Bool, h: Bo.True(Bool.or(Bool.or(a, b), c))) -> Bo.True(Bool.or(b, Bool.or(a, c))):
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: h

def drop_if(b: Bool, +k: Ctx.Name(), +j: Ctx.Name(), -c: Bool, -d: Bool, +r: Ctx.Names(), hr: Bo.False(Th.Names.has(r, k)), hj: Bo.True(Th.Names.has(r, j)), e: {Sd.Name.is_eq(k, j) == b : Bool}, h: Bo.True(Bool.or(Bool.or(b, c), d))) -> Bo.True(Bool.or(c, d)):
  match b:
    case True{}: K.ft(Bo.True(Bool.or(c, d)), Equal.trans(Bool, True{}, Th.Names.has(r, k), False{}, Equal.trans(Bool, True{}, Th.Names.has(r, j), Th.Names.has(r, k), Equal.sym(Bool, Th.Names.has(r, j), True{}, hj), Equal.cong(Ctx.Name(), Bool, u => Th.Names.has(r, u), j, k, Equal.sym(Ctx.Name(), k, j, Np.name.eq(k, j, e)))), hr))
    case False{}: h

def hit_in(m: Bool, +k: Ctx.Name(), +js: Ctx.Names(), +s: Ctx.Marks(), +r: Ctx.Names(), +refs: Refs(), +i: Inner(r, r, refs), +o: Off(r, s), +ejs: {js == Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)) : Ctx.Names()}, +em: {Th.Names.has(r, k) == m : Bool}, h: Bo.True(Y.Names.meet.go(js, Y.Marks.has(k, s), s))) -> Bo.False(Th.Names.has(r, k)):
  match m:
    case True{}: K.ft(Bo.False(Th.Names.has(r, k)), Equal.trans(Bool, True{}, Y.Names.meet.go(js, Y.Marks.has(k, s), s), False{}, Equal.sym(Bool, Y.Names.meet.go(js, Y.Marks.has(k, s), s), True{}, h), Ck.meet_go_no(Y.Marks.has(k, s), js, s, off_at(r, s, k, o, em), meet_no(js, r, s, o, (%Equal.sym(Ctx.Names(), js, Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)), ejs) : O.In(_, r); inner_at(r, r, refs, k, i, em))))))
    case False{}: em

def one_step(b: Bool, +k: Ctx.Name(), +js: Ctx.Names(), +free: Ctx.Names(), +s: Ctx.Marks(), +more: Bool, +r: Ctx.Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Ctx.Name(), +rest: Ctx.Names(), +hj: Bo.True(Th.Names.has(r, j)), +ejs: {js == Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs)) : Ctx.Names()}, eb: {Y.Names.meet.go(js, Y.Marks.has(k, s), s) == b : Bool}, x: Holds(Y.Free{free, s, more}, r, j, Con{k, rest})) -> Holds(Y.Free.if(b, k, Y.Free{free, s, more}), r, j, rest):
  match b x:
    case True{} Sp.And{+o, h}:
      +no = hit_in(Th.Names.has(r, k), k, js, s, r, refs, i, o, ejs, {==}, eb)
      Sp.And{off_put(r, k, s, o, no), drop_if(Sd.Name.is_eq(k, j), k, j, Th.Names.has(rest, j), Th.Names.has(free, j), r, no, hj, {==}, h)}
    case False{} Sp.And{o, h}: Sp.And{o, or_move(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), Th.Names.has(free, j), h)}

def step(x: Y.Free, +k: Ctx.Name(), +r: Ctx.Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Ctx.Name(), +rest: Ctx.Names(), +hj: Bo.True(Th.Names.has(r, j)), h: Holds(x, r, j, Con{k, rest})) -> Holds(Y.Free.if(Y.Free.hit(x, k, Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs))), k, x), r, j, rest):
  match x:
    case Y.Free{+free, +s, +more}:
      +js = Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs))
      one_step(Y.Names.meet.go(js, Y.Marks.has(k, s), s), k, js, free, s, more, r, refs, i, j, rest, hj, {==}, {==}, h)

def pass(ks: Ctx.Names(), +x: Y.Free, +r: Ctx.Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Ctx.Name(), +hj: Bo.True(Th.Names.has(r, j)), h: Holds(x, r, j, ks)) -> Holds(Y.Free.pass(ks, refs, x), r, j, Nil{}):
  match ks:
    case Nil{}: h
    case Con{+k, +rest}: pass(rest, Y.Free.if(Y.Free.hit(x, k, Y.Refs.list(Nm.Trie.get(Ctx.Names(), k, refs))), k, x), r, refs, i, j, hj, step(x, k, r, refs, i, j, rest, hj, h))

def or_none(a: Bool, h: Bo.True(a)) -> Bo.True(Bool.or(a, False{})):
  match a:
    case True{}: {==}
    case False{}: h

def close(n: Nat, x: Y.Free, +r: Ctx.Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Ctx.Name(), +hj: Bo.True(Th.Names.has(r, j)), h: Holds(x, r, j, Nil{})) -> Bo.True(Th.Names.has(Y.Free.close(n, x, refs), j)):
  match n x h:
    case 0n Y.Free{_, _, _} Sp.And{_, h}: h
    case 1n+_ Y.Free{_, _, False{}} Sp.And{_, h}: h
    case 1n++m Y.Free{+free, +s, True{}} Sp.And{+o, h}: close(m, Y.Free.pass(free, refs, Y.Free{Nil{}, s, False{}}), r, refs, i, j, hj, pass(free, Y.Free{Nil{}, s, False{}}, r, refs, i, j, hj, Sp.And{o, or_none(Th.Names.has(free, j), h)}))

# a name of r that is asked for is free
def free_has(x: Y.Index, +all: Ctx.Names(), +s: Ctx.Marks(), +r: Ctx.Names(), +i: Inner(r, r, Re.Ix.refs(x)), +j: Ctx.Name(), +hj: Bo.True(Th.Names.has(r, j)), +ha: Bo.True(Th.Names.has(all, j)), +o: Off(r, s)) -> Bo.True(Th.Names.has(Y.Index.free(x, all, s), j)):
  match x:
    case Y.Index{+refs, _}: close(List.length(&2, Ctx.Name(), all), Y.Free{all, s, True{}}, r, refs, i, j, hj, Sp.And{o, ha})

# What rests on a hole
# --------------------

def over_if(b: Bool, c: Bool, +k: Ctx.Name(), +s: Ctx.Marks(), +r: Ctx.Names(), ec: {Th.Names.has(r, k) == c : Bool}, h: Bo.True(c) -> Bo.True(b), o: Off(r, s)) -> Off(r, V.Names.over.if(b, k, s)):
  match b c:
    case True{} _: o
    case False{} True{}: K.ff(Off(r, Y.Marks.put(k, s)), h({==}))
    case False{} False{}: off_put(r, k, s, o, ec)

def over_off(ks: Ctx.Names(), +x: Y.Index, +all: Ctx.Names(), +s: Ctx.Marks(), +r: Ctx.Names(), +i: Inner(r, r, Re.Ix.refs(x)), +ha: O.In(ks, all), +o: Off(r, s)) -> Off(r, V.Names.over(ks, V.Marks.of(Y.Index.free(x, all, s)))):
  match ks:
    case Nil{}: off_empty(r)
    case Con{+k, +rest}:
      +free = Y.Index.free(x, all, s)
      over_if(Y.Marks.has(k, V.Marks.of(free)), Th.Names.has(r, k), k, V.Names.over(rest, V.Marks.of(free)), r, {==}, y => (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(free)), Th.Names.has(free, k), Ck.marks(free, k)) : Bo.True(_); free_has(x, all, s, r, i, k, y, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), ha), o)), over_off(rest, x, all, s, r, i, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), ha), o))

# the names of ks are not marked for a list that has no one of them

def off_marks(r: Ctx.Names(), +open: Ctx.Names(), +h: Bo.True(Sl.Names.apart(r, open))) -> Off(r, V.Marks.of(open)):
  match r:
    case Nil{}: Unit{}
    case Con{+k, +rest}: ((%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(open)), Th.Names.has(open, k), Ck.marks(open, k)) : Bo.False(_); K.not.t(Th.Names.has(open, k), K.and.l(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h))), off_marks(rest, open, K.and.r(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h)))

# the names of the defs of a name of r are in r, when the defs of r name only names of r
def add_in(b: Bool, +k: Ctx.Name(), +l: Ctx.Names(), +r: Ctx.Names(), hk: Bo.True(Th.Names.has(r, k)), h: O.In(l, r)) -> O.In(Re.Add(b, k, l), r):
  match b:
    case True{}: h
    case False{}: K.and.i(Th.Names.has(r, k), Th.Names.within(l, r), hk, h)

def sn_in(t: Bk.Term, +l: Ctx.Names(), +r: Ctx.Names(), +w: Bo.True(Sl.Term.within(t, r)), +h: O.In(l, r)) -> O.In(Re.Sn(t, l), r):
  Tr.with_term(t, u => @+w0: Bo.True(Sl.Term.within(u, r)) -> @+h0: O.In(l, r) -> O.In(Re.Sn(u, l), r), +u => +w0 => +h0 => (%Equal.sym(Ctx.Names(), Re.Sn(u, l), Tr.rfold(~Unit, ~Ctx.Names(), ~(_ => k => l0 => Re.Add(Th.Names.has(l0, k), k, l0)), Unit{}, Tr.rtree(u), l), Re.sn_eq(u, l)) : O.In(_, r) Tr.rfold_and_fwd(~Unit, ~Ctx.Names(), ~Unit, ~Ctx.Names(), ~False{}, ~(_ => k => l0 => Re.Add(Th.Names.has(l0, k), k, l0)), ~(r0 => k => Th.Names.has(r0, k)), ~(_ => r0 => _ => l0 => O.In(l0, r0)), ~(_ => r0 => _ => k => l0 => hw => hl => add_in(Th.Names.has(l0, k), k, l0, r0, hw, hl)), Unit{}, r, Unit{}, Tr.rtree(u), l, (%Tr.within_eq(r, u) : Bo.True(_); w0), h0)))(w, h)

def ns_in(+T: Bk.Term, +v: Bk.Term, +r: Ctx.Names(), hT: Bo.True(Sl.Term.within(T, r)), hv: Bo.True(Sl.Term.within(v, r))) -> O.In(Re.Ns(T, v), r):
  sn_in(T, Re.Sn(v, Nil{}), r, hT, sn_in(v, Nil{}, r, hv, {==}))

def spec_step(b: Bool, c: Bool, +n: Ctx.Name(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +m: Re.Found(), +r: Ctx.Names(), ec: {Th.Names.has(r, n) == c : Bool}, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hk: Bo.True(Th.Names.has(r, k)), h: Bo.True(Sl.Defs.within(D.Defs.keep.if(c, Bk.Def{n, T, v, o}, kept), r)), go: Bo.True(Sl.Defs.within(kept, r)) -> O.In(Y.Refs.list(m), r)) -> O.In(Y.Refs.list(Re.Spec.if(b, Re.Ns(T, v), m)), r):
  match b c:
    case True{} True{}:
      +h = h
      +w = K.and.l(Bool.and(Sl.Term.within(T, r), Sl.Term.within(v, r)), Sl.Defs.within(kept, r), h)
      Re.join_in(Re.Ns(T, v), Y.Refs.list(m), r, ns_in(T, v, r, K.and.l(Sl.Term.within(T, r), Sl.Term.within(v, r), w), K.and.r(Sl.Term.within(T, r), Sl.Term.within(v, r), w)), go(K.and.r(Bool.and(Sl.Term.within(T, r), Sl.Term.within(v, r)), Sl.Defs.within(kept, r), h)))
    case True{} False{}: K.ft(O.In(Re.Join(Re.Ns(T, v), Y.Refs.list(m)), r), Equal.trans(Bool, True{}, Th.Names.has(r, n), False{}, Equal.sym(Bool, Th.Names.has(r, n), True{}, (%Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, eb)) : Bo.True(Th.Names.has(r, _)); hk)), ec))
    case False{} True{}: go(K.and.r(Bool.and(Sl.Term.within(T, r), Sl.Term.within(v, r)), Sl.Defs.within(kept, r), h))
    case False{} False{}: go(h)

def spec_in(ds: Ctx.Defs(), +r: Ctx.Names(), +k: Ctx.Name(), +hk: Bo.True(Th.Names.has(r, k)), h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, r), r))) -> O.In(Y.Refs.list(Re.Spec(ds, k)), r):
  match ds:
    case Nil{}: {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}: spec_step(Sd.Name.is_eq(n, k), Th.Names.has(r, n), n, k, T, v, o, D.Defs.keep(rest, r), Re.Spec(rest, k), r, {==}, {==}, hk, h, y => spec_in(rest, r, k, hk, y))

def inner(ls: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Ctx.Names(), +hl: O.In(ls, r), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, r), r))) -> Inner(ls, r, Re.Ix.refs(Sh.Shelf.x(x))):
  match ls:
    case Nil{}: Unit{}
    case Con{+k, +rest}: ((%Equal.sym(Re.Found(), Nm.Trie.get(Ctx.Names(), k, Re.Ix.refs(Sh.Shelf.x(x))), Re.Spec(ds, k), Sf.serves(x, ds, sf, k)) : O.In(Y.Refs.list(_), r); spec_in(ds, r, k, K.and.l(Th.Names.has(r, k), Th.Names.within(rest, r), hl), h)), inner(rest, x, ds, sf, r, K.and.r(Th.Names.has(r, k), Th.Names.within(rest, r), hl), h))

def there_has_if(b: Bool, +k: Ctx.Name(), +j: Ctx.Name(), -rest: Ctx.Names(), +there: Ctx.Names(), go: Bo.False(Th.Names.has(rest, j)) -> Bo.False(Th.Names.has(there, j)), h: Sp.And<Bo.False(Sd.Name.is_eq(k, j)), Bo.False(Th.Names.has(rest, j))>) -> Bo.False(Th.Names.has(V.Names.known.if(b, k, there), j)):
  match b h:
    case True{} Sp.And{+a, h}: %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, a) : Bo.False(Bool.or(_, Th.Names.has(there, j))); go(h)
    case False{} Sp.And{_, h}: go(h)

# the open names with a def are some of the open names
def there_has(open: Ctx.Names(), +x: Y.Index, +j: Ctx.Name(), h: Bo.False(Th.Names.has(open, j))) -> Bo.False(Th.Names.has(V.Names.there(open, x), j)):
  match open:
    case Nil{}: {==}
    case Con{+k, +rest}: there_has_if(V.Index.has(x, k), k, j, rest, V.Names.there(rest, x), y => there_has(rest, x, j, y), or_no(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), h))

def there_apart(r: Ctx.Names(), +open: Ctx.Names(), +x: Y.Index, +h: Bo.True(Sl.Names.apart(r, open))) -> Bo.True(Sl.Names.apart(r, V.Names.there(open, x))):
  match r:
    case Nil{}: {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Th.Names.has(V.Names.there(open, x), k), False{}, there_has(open, x, k, K.not.t(Th.Names.has(open, k), K.and.l(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h)))) :
        Bo.True(Bool.and(Bool.not(_), Sl.Names.apart(rest, V.Names.there(open, x))))
      there_apart(rest, open, x, K.and.r(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h))

# no name of a closed list, in which each hole has no def, rests on a hole
def over_there(open: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Ctx.Names(), +ap: Bo.True(Sl.Names.apart(r, V.Names.there(open, Sh.Shelf.x(x)))), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, r), r))) -> Off(r, V.Open.over(open, x)):
  match open:
    case Nil{}: off_empty(r)
    case Con{+k, +rest}:
      +all = Sl.Defs.names(Sh.Shelf.defs(x))
      over_off(all, Sh.Shelf.x(x), all, V.Marks.of(V.Names.there(Con{k, rest}, Sh.Shelf.x(x))), r, inner(r, x, ds, sf, r, O.in_self(r), h), O.in_self(all), off_marks(r, V.Names.there(Con{k, rest}, Sh.Shelf.x(x)), ap))

# no name of a closed list without holes rests on a hole
def open_over(+open: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Ctx.Names(), +ap: Bo.True(Sl.Names.apart(r, open)), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, r), r))) -> Off(r, V.Open.over(open, x)):
  over_there(open, x, ds, sf, r, there_apart(r, open, Sh.Shelf.x(x), ap), h)

# so a question for some of them rests on no hole
def not_holed(+ks: Ctx.Names(), +open: Ctx.Names(), +x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Ctx.Names(), +hk: O.In(ks, r), +ap: Bo.True(Sl.Names.apart(r, open)), +h: Bo.True(Sl.Defs.within(D.Defs.keep(ds, r), r))) -> Bo.False(Y.Names.meet(ks, V.Open.over(open, x))):
  meet_no(ks, r, V.Open.over(open, x), open_over(open, x, ds, sf, r, ap, h), hk)
