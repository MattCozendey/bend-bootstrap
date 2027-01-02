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
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/swaps.bend as Sw
import ./refs.bend as Rf
import ./terms.bend as Te

# The names that rest on a hole
# =============================
#
# r: names whose defs name only names of r, and no one of them is open. Then V.Open.over has no one of them.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Marks() -> Data:
  Nm.Trie<Bool>

def Refs() -> Data:
  Nm.Trie<List<&2, List<&2, Word(8n)>>>

# no name of r is marked
def Off(r: Names(), +s: Marks()) -> Data:
  match r:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, K.No(Y.Marks.has(k, s)), _ => Off(rest, s)>

def off_at(r: Names(), +s: Marks(), +k: Name(), +o: Off(r, s), h: K.Yes(Th.Names.has(r, k))) -> K.No(Y.Marks.has(k, s)):
  match r o:
    case Nil{} _:
      K.ff(K.No(Y.Marks.has(k, s)), h)
    case Con{+j, +rest} Tuple{a, +b}:
      By.bool.of(Sd.Name.is_eq(j, k), b2 => @h2: K.Yes(Te.or.of2(b2, rest, k)) -> K.No(Y.Marks.has(k, s)), e => h2 => (%Np.name.eq(j, k, e) : K.No(Y.Marks.has(_, s)); a), e => h2 => off_at(rest, s, k, b, h2))(h)

def meet_no(ks: Names(), +r: Names(), +s: Marks(), +o: Off(r, s), +h: O.In(ks, r)) -> K.No(Y.Names.meet(ks, s)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, s), False{}, off_at(r, s, k, o, K.and.l(Th.Names.has(r, k), Th.Names.within(rest, r), h))) : K.No(Bool.or(_, Y.Names.meet(rest, s)))
      meet_no(rest, r, s, o, K.and.r(Th.Names.has(r, k), Th.Names.within(rest, r), h))

# a mark for another name changes nothing
def put_other(+j: Name(), +k: Name(), +s: Marks(), e: K.No(Sd.Name.is_eq(j, k)), h: K.No(Y.Marks.has(j, s))) -> K.No(Y.Marks.has(j, Y.Marks.put(k, s))):
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, k, Some{True{}}, s)), Nm.Trie.get(Bool, j, s), Np.get.other(Bool, j, k, Some{True{}}, s, e)) : K.No(Maybe.is_some(&2, Bool, _))
  h

def or_no(a: Bool, -b: Bool, h: K.No(Bool.or(a, b))) -> Sp.And<K.No(a), K.No(b)>:
  match a:
    case True{}:
      K.ft(Sp.And<K.No(a), K.No(b)>, h)
    case False{}:
      Sp.And{{==}, h}

def off_put(r: Names(), +k: Name(), +s: Marks(), o: Off(r, s), h: K.No(Th.Names.has(r, k))) -> Off(r, Y.Marks.put(k, s)):
  match r o:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, +b}:
      {\{Sp.And: a2 => b2 => (put_other(j, k, s, a2, a), off_put(rest, k, s, b, b2)); \{}} : @x2: Sp.And<K.No(Sd.Name.is_eq(j, k)), K.No(Th.Names.has(rest, k))> -> Off(Con{j, rest}, Y.Marks.put(k, s))}(or_no(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h))

def off_empty(r: Names()) -> Off(r, Nm.Trie.empty{}):
  match r:
    case Nil{}:
      Unit{}
    case Con{+k, rest}:
      (Ck.marks_empty(k), off_empty(rest))

# the refs of each name of r are in r
def Inner(ls: Names(), +r: Names(), +refs: Refs()) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r), _ => Inner(rest, r, refs)>

def inner_at(ls: Names(), +r: Names(), +refs: Refs(), +k: Name(), +i: Inner(ls, r, refs), h: K.Yes(Th.Names.has(ls, k))) -> O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r):
  match ls i:
    case Nil{} _:
      K.ff(O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r), h)
    case Con{+j, +rest} Tuple{a, +b}:
      By.bool.of(Sd.Name.is_eq(j, k), b2 => @h2: K.Yes(Te.or.of2(b2, rest, k)) -> O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r), e => h2 => (%Np.name.eq(j, k, e) : O.In(Y.Refs.list(Nm.Trie.get(Names(), _, refs)), r); a), e => h2 => inner_at(rest, r, refs, k, b, h2))(h)

# One pass
# --------

# j is in what is free
def Holds(x: Y.Free, +r: Names(), +j: Name(), +ks: Names()) -> Data:
  match x:
    case Y.Free{free, s, _}:
      Sp.And<Off(r, s), K.Yes(Te.or.has2(ks, j, free))>

def pass(ks: Names(), +x: Y.Free, +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Name(), +hj: K.Yes(Th.Names.has(r, j)), h: Holds(x, r, j, ks)) -> Holds(Y.Free.pass(ks, refs, x), r, j, Nil{}):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +t2 = Th.Names.has(r, k)
      +t1 = Y.Refs.list(Nm.Trie.get(Names(), k, refs))
      pass(rest, Y.Free.if(Y.Free.hit(x, k, t1), k, x), r, refs, i, j, hj, {\{Y.Free: +free => +s => +more => h5 => (+js = t1; {\{True: eb2 => \{Sp.And: +o => h4 => (+no = By.bool.of(t2, m => K.No(t2), +em => K.ft(K.No(t2), (%eb2 : {_ == False{} : Bool}; By.bool(Y.Marks.has(k, s), a => @ha: K.No(a) -> K.No(Bool.or(a, Y.Names.meet(js, s))), ha => K.ft(K.No(True{}), ha), ha => meet_no(js, r, s, o, (%Equal.sym(Names(), js, t1, {==}) : O.In(_, r); inner_at(r, r, refs, k, i, em))))(off_at(r, s, k, o, em)))), em => em); Sp.And{off_put(r, k, s, o, no), By.bool.of(Sd.Name.is_eq(k, j), b2 => @h2: K.Yes(Bool.or(Te.or.of2(b2, rest, j), Th.Names.has(free, j))) -> K.Yes(Te.or.has2(rest, j, free)), e => h2 => K.ft(K.Yes(Te.or.has2(rest, j, free)), (%no : {True{} == _ : Bool}; %hj : {_ == t2 : Bool}; Equal.cong(Name(), Bool, u => Th.Names.has(r, u), j, k, Equal.sym(Name(), k, j, Np.name.eq(k, j, e))))), e => h2 => h2)(h4)}); \{}}; \{False: eb2 => \{Sp.And: o => h4 => Sp.And{o, {\{True: \{True: h3 => {==}; \{False: h3 => {==}; \{}}}; \{False: _ => h3 => h3; \{}}} : @a2: Bool -> @b3: Bool -> @h3: K.Yes(Bool.or(Bool.or(a2, b3), Th.Names.has(free, j))) -> K.Yes(Bool.or(b3, Te.or.of2(a2, free, j)))}(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), h4)}; \{}}; \{}}} : @b4: Bool -> @eb2: {Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)) == b4 : Bool} -> @x2: Holds(Y.Free{free, s, more}, r, j, Con{k, rest}) -> Holds(Y.Free.if(b4, k, Y.Free{free, s, more}), r, j, rest)}(Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)), {==}, h5)); \{}} : @x3: Y.Free -> @h5: Holds(x3, r, j, Con{k, rest}) -> Holds(Y.Free.if(Y.Free.hit(x3, k, t1), k, x3), r, j, rest)}(x, h))

def close(n: Nat, x: Y.Free, +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Name(), +hj: K.Yes(Th.Names.has(r, j)), h: Holds(x, r, j, Nil{})) -> K.Yes(Th.Names.has(Y.Free.close(n, x, refs), j)):
  match n x h:
    case 0n Y.Free{_, _, _} Sp.And{_, h}:
      h
    case 1n+_ Y.Free{_, _, False{}} Sp.And{_, h}:
      h
    case 1n++m Y.Free{+free, +s, True{}} Sp.And{+o, h}:
      close(m, Y.Free.pass(free, refs, Y.Free{Nil{}, s, False{}}), r, refs, i, j, hj, pass(free, Y.Free{Nil{}, s, False{}}, r, refs, i, j, hj, Sp.And{o, By.bool(Th.Names.has(free, j), a => @h2: K.Yes(a) -> K.Yes(Bool.or(a, False{})), h2 => {==}, h2 => h2)(h)}))

# What rests on a hole
# --------------------

def over_if(b: Bool, c: Bool, +k: Name(), +s: Marks(), +r: Names(), ec: {Th.Names.has(r, k) == c : Bool}, h: K.Yes(c) -> K.Yes(b), o: Off(r, s)) -> Off(r, V.Names.over.if(b, k, s)):
  match b c:
    case True{} _:
      o
    case False{} True{}:
      K.ff(Off(r, Y.Marks.put(k, s)), h({==}))
    case False{} False{}:
      off_put(r, k, s, o, ec)

def over_off(ks: Names(), +x: Y.Index, +all: Names(), +s: Marks(), +r: Names(), +i: Inner(r, r, Re.Ix.refs(x)), +ha: O.In(ks, all), +o: Off(r, s)) -> Off(r, V.Names.over(ks, V.Marks.of(Y.Index.free(x, all, s)))):
  match ks:
    case Nil{}:
      off_empty(r)
    case Con{+k, +rest}:
      +free = Y.Index.free(x, all, s)
      over_if(Y.Marks.has(k, V.Marks.of(free)), Th.Names.has(r, k), k, V.Names.over(rest, V.Marks.of(free)), r, {==},
        y => (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(free)), Th.Names.has(free, k), Ck.marks(free, k)) : K.Yes(_); {\{Y.Index: refs => _ => i2 => close(List.length(&2, Name(), all), Y.Free{all, s, True{}}, r, refs, i2, k, y, Sp.And{o, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), ha)}); \{}} : @x2: Y.Index -> @+i2: Inner(r, r, Re.Ix.refs(x2)) -> K.Yes(Th.Names.has(Y.Index.free(x2, all, s), k))}(x, i)),
        over_off(rest, x, all, s, r, i, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), ha), o))
def off_marks(r: Names(), +open: Names(), +h: K.Yes(Sl.Names.apart(r, open))) -> Off(r, V.Marks.of(open)):
  match r:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      ((%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(open)), Th.Names.has(open, k), Ck.marks(open, k)) : K.No(_); K.not.t(Th.Names.has(open, k), K.and.l(Te.not.of2(open, k), Sl.Names.apart(rest, open), h))),
        off_marks(rest, open, K.and.r(Te.not.of2(open, k), Sl.Names.apart(rest, open), h)))

# the names of the defs of a name of r are in r, when the defs of r name only names of r
def add_in(b: Bool, +k: Name(), +l: Names(), +r: Names(), hk: {Th.Names.has(r, k) == True{} : Bool}, h: O.In(l, r)) -> O.In(Re.Add(b, k, l), r):
  match b:
    case True{}:
      h
    case False{}:
      K.and.i(Th.Names.has(r, k), Th.Names.within(l, r), hk, h)

def sn_in(t: Bk.Term, +l: Names(), +r: Names(), +w: {Sl.Term.within(t, r) == True{} : Bool}, +h: O.In(l, r)) -> O.In(Re.Sn(t, l), r):
  match t:
    case Bk.Term.Ref{+k}:
      add_in(Th.Names.has(l, k), k, l, r, w, h)
    case Bk.Term.Typ{+a}:
      sn_in(a, l, r, w, h)
    case Bk.Term.Lam{_, +a}:
      sn_in(a, l, r, w, h)
    case Bk.Term.Prj{+a}:
      sn_in(a, l, r, w, h)
    case Bk.Term.Ann{+a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.Let{_, +a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.Min{+a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.All{_, +a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.App{_, +a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.Sig{_, +a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.Tup{_, +a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.Mat{_, +a, +b}:
      sn_in(a, Re.Sn(b, l), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), w), sn_in(b, l, r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), w), h))
    case Bk.Term.Eql{+a, +b, +c}:
      +ab = K.and.l(Bool.and(Sl.Term.within(a, r), Sl.Term.within(b, r)), Sl.Term.within(c, r), w)
      sn_in(a, Re.Sn(b, Re.Sn(c, l)), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), ab), sn_in(b, Re.Sn(c, l), r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), ab), sn_in(c, l, r, K.and.r(Bool.and(Sl.Term.within(a, r), Sl.Term.within(b, r)), Sl.Term.within(c, r), w), h)))
    case Bk.Term.Rwt{+a, +b, +c}:
      +ab = K.and.l(Bool.and(Sl.Term.within(a, r), Sl.Term.within(b, r)), Sl.Term.within(c, r), w)
      sn_in(a, Re.Sn(b, Re.Sn(c, l)), r, K.and.l(Sl.Term.within(a, r), Sl.Term.within(b, r), ab), sn_in(b, Re.Sn(c, l), r, K.and.r(Sl.Term.within(a, r), Sl.Term.within(b, r), ab), sn_in(c, l, r, K.and.r(Bool.and(Sl.Term.within(a, r), Sl.Term.within(b, r)), Sl.Term.within(c, r), w), h)))
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Rfl{}:
      h

def spec_in(ds: Defs(), +r: Names(), +k: Name(), +hk: K.Yes(Th.Names.has(r, k)), h: K.Yes(Te.within.keep(ds, r))) -> O.In(Y.Refs.list(Re.Spec(ds, k)), r):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      -t1 = Te.within.keep(rest, r)
      {\{True: \{True: ec2 => eb2 => h3 => (+h2 = h3; +w = K.and.l(Te.and.within(T, r, v), t1, h2); Re.join_in(Re.Ns(T, v), Y.Refs.list(Re.Spec(rest, k)), r, sn_in(T, Re.Sn(v, Nil{}), r, K.and.l(Sl.Term.within(T, r), Sl.Term.within(v, r), w), sn_in(v, Nil{}, r, K.and.r(Sl.Term.within(T, r), Sl.Term.within(v, r), w), {==})), spec_in(rest, r, k, hk, K.and.r(Te.and.within(T, r, v), t1, h2)))); \{False: ec2 => eb2 => h3 => K.ft(O.In(Re.Join(Re.Ns(T, v), Y.Refs.list(Re.Spec(rest, k))), r), (%ec2 : {True{} == _ : Bool}; Equal.sym(Bool, Th.Names.has(r, n), True{}, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb2)) : K.Yes(Th.Names.has(r, _)); hk)))); \{}}}; \{False: \{True: ec2 => eb2 => h3 => spec_in(rest, r, k, hk, K.and.r(Te.and.within(T, r, v), t1, h3)); \{False: ec2 => eb2 => h3 => spec_in(rest, r, k, hk, h3); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @ec2: {Th.Names.has(r, n) == c2 : Bool} -> @eb2: {Sd.Name.is_eq(n, k) == b2 : Bool} -> @h3: K.Yes(Sl.Defs.within(Te.if.Def(c2, n, T, v, o, rest, r), r)) -> O.In(Y.Refs.list(Re.Spec.if(b2, Re.Ns(T, v), Re.Spec(rest, k))), r)}(Sd.Name.is_eq(n, k), Th.Names.has(r, n), {==}, {==}, h)

def inner(ls: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +hl: O.In(ls, r), +h: K.Yes(Te.within.keep(ds, r))) -> Inner(ls, r, Re.Ix.refs(Sh.Shelf.x(x))):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      ((%Equal.sym(Re.Found(), Nm.Trie.get(Names(), k, Re.Ix.refs(Sh.Shelf.x(x))), Re.Spec(ds, k), Sf.serves(x, ds, sf, k)) : O.In(Y.Refs.list(_), r); spec_in(ds, r, k, K.and.l(Th.Names.has(r, k), Th.Names.within(rest, r), hl), h)),
        inner(rest, x, ds, sf, r, K.and.r(Th.Names.has(r, k), Th.Names.within(rest, r), hl), h))

def there_has_if(b: Bool, +k: Name(), +j: Name(), -rest: Names(), +there: Names(), go: {Th.Names.has(rest, j) == False{} : Bool} -> {Th.Names.has(there, j) == False{} : Bool}, h: Sp.And<{Sd.Name.is_eq(k, j) == False{} : Bool}, {Th.Names.has(rest, j) == False{} : Bool}>) ->
  {Th.Names.has(V.Names.known.if(b, k, there), j) == False{} : Bool}:
  match b h:
    case True{} Sp.And{+a, h}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, a) : {Bool.or(_, Th.Names.has(there, j)) == False{} : Bool}
      go(h)
    case False{} Sp.And{_, h}:
      go(h)

# the open names with a def are some of the open names
def there_has(open: Names(), +x: Y.Index, +j: Name(), h: {Th.Names.has(open, j) == False{} : Bool}) -> {Th.Names.has(V.Names.there(open, x), j) == False{} : Bool}:
  match open:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      there_has_if(V.Index.has(x, k), k, j, rest, V.Names.there(rest, x), y => there_has(rest, x, j, y), or_no(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), h))

def there_apart(r: Names(), +open: Names(), +x: Y.Index, +h: K.Yes(Sl.Names.apart(r, open))) -> K.Yes(Sl.Names.apart(r, V.Names.there(open, x))):
  match r:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Th.Names.has(V.Names.there(open, x), k), False{}, there_has(open, x, k, K.not.t(Th.Names.has(open, k), K.and.l(Te.not.of2(open, k), Sl.Names.apart(rest, open), h)))) :
        K.Yes(Bool.and(Bool.not(_), Sl.Names.apart(rest, V.Names.there(open, x))))
      there_apart(rest, open, x, K.and.r(Te.not.of2(open, k), Sl.Names.apart(rest, open), h))

# no name of a closed list, in which each hole has no def, rests on a hole
def over_there(open: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +ap: K.Yes(Sl.Names.apart(r, V.Names.there(open, Sh.Shelf.x(x)))), +h: K.Yes(Te.within.keep(ds, r))) -> Off(r, V.Open.over(open, x)):
  match open:
    case Nil{}:
      off_empty(r)
    case Con{+k, +rest}:
      +all = Sl.Defs.names(Sh.Shelf.defs(x))
      over_off(all, Sh.Shelf.x(x), all, V.Marks.of(V.Names.there(open, Sh.Shelf.x(x))), r, inner(r, x, ds, sf, r, O.in_self(r), h), O.in_self(all), off_marks(r, V.Names.there(open, Sh.Shelf.x(x)), ap))

# so a question for some of them rests on no hole
def not_holed(+ks: Names(), +open: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +hk: O.In(ks, r), +ap: K.Yes(Sl.Names.apart(r, open)), +h: K.Yes(Te.within.keep(ds, r))) -> K.No(Y.Names.meet(ks, V.Open.over(open, x))):
  meet_no(ks, r, V.Open.over(open, x), over_there(open, x, ds, sf, r, there_apart(r, open, Sh.Shelf.x(x), ap), h), hk)

# the names of ks are not marked for a list that has no one of them
def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({b == False{} : Bool}, h)
    case False{}:
      {==}
