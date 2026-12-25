import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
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
      Sigma<&2, &2, {Y.Marks.has(k, s) == False{} : Bool}, _ => Off(rest, s)>

def off_if(b: Bool, +j: Name(), +k: Name(), +s: Marks(), +rest: Names(), e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: {Y.Marks.has(j, s) == False{} : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> {Y.Marks.has(k, s) == False{} : Bool}) -> {Y.Marks.has(k, s) == False{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Y.Marks.has(_, s) == False{} : Bool}
      hj
    case False{}:
      go(h)

def off_at(r: Names(), +s: Marks(), +k: Name(), +o: Off(r, s), h: {Th.Names.has(r, k) == True{} : Bool}) -> {Y.Marks.has(k, s) == False{} : Bool}:
  match r o:
    case Nil{} _:
      K.ff({Y.Marks.has(k, s) == False{} : Bool}, h)
    case Con{+j, +rest} Tuple{a, +b}:
      off_if(Sd.Name.is_eq(j, k), j, k, s, rest, {==}, a, h, y => off_at(rest, s, k, b, y))

def meet_no(ks: Names(), +r: Names(), +s: Marks(), +o: Off(r, s), +h: O.In(ks, r)) -> {Y.Names.meet(ks, s) == False{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Y.Marks.has(k, s), False{}, off_at(r, s, k, o, K.and.l(Th.Names.has(r, k), Th.Names.within(rest, r), h))) : {Bool.or(_, Y.Names.meet(rest, s)) == False{} : Bool}
      meet_no(rest, r, s, o, K.and.r(Th.Names.has(r, k), Th.Names.within(rest, r), h))

# a mark for another name changes nothing
def put_other(+j: Name(), +k: Name(), +s: Marks(), e: {Sd.Name.is_eq(j, k) == False{} : Bool}, h: {Y.Marks.has(j, s) == False{} : Bool}) -> {Y.Marks.has(j, Y.Marks.put(k, s)) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Bool>, Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, k, Some{True{}}, s)), Nm.Trie.get(Bool, j, s), Np.get.other(Bool, j, k, Some{True{}}, s, e)) : {Maybe.is_some(&2, Bool, _) == False{} : Bool}
  h

def or_no(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Sp.And<{a == False{} : Bool}, {b == False{} : Bool}>:
  match a:
    case True{}:
      K.ft(Sp.And<{True{} == False{} : Bool}, {b == False{} : Bool}>, h)
    case False{}:
      Sp.And{{==}, h}

def off_put_next(+j: Name(), +rest: Names(), +k: Name(), +s: Marks(), x: Sp.And<{Sd.Name.is_eq(j, k) == False{} : Bool}, {Th.Names.has(rest, k) == False{} : Bool}>, hj: {Y.Marks.has(j, s) == False{} : Bool}, go: {Th.Names.has(rest, k) == False{} : Bool} -> Off(rest, Y.Marks.put(k, s))) -> Off(Con{j, rest}, Y.Marks.put(k, s)):
  match x:
    case Sp.And{a, b}:
      (put_other(j, k, s, a, hj), go(b))

def off_put(r: Names(), +k: Name(), +s: Marks(), o: Off(r, s), h: {Th.Names.has(r, k) == False{} : Bool}) -> Off(r, Y.Marks.put(k, s)):
  match r o:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{a, +b}:
      off_put_next(j, rest, k, s, or_no(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), h), a, y => off_put(rest, k, s, b, y))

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

def inner_if(b: Bool, +j: Name(), +k: Name(), +r: Names(), +refs: Refs(), +rest: Names(), e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: O.In(Y.Refs.list(Nm.Trie.get(Names(), j, refs)), r), h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: {Th.Names.has(rest, k) == True{} : Bool} -> O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r)) -> O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : O.In(Y.Refs.list(Nm.Trie.get(Names(), _, refs)), r)
      hj
    case False{}:
      go(h)

def inner_at(ls: Names(), +r: Names(), +refs: Refs(), +k: Name(), +i: Inner(ls, r, refs), h: {Th.Names.has(ls, k) == True{} : Bool}) -> O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r):
  match ls i:
    case Nil{} _:
      K.ff(O.In(Y.Refs.list(Nm.Trie.get(Names(), k, refs)), r), h)
    case Con{+j, +rest} Tuple{a, +b}:
      inner_if(Sd.Name.is_eq(j, k), j, k, r, refs, rest, {==}, a, h, y => inner_at(rest, r, refs, k, b, y))

# One pass
# --------

# j is in what is free
def Holds(x: Y.Free, +r: Names(), +j: Name(), +ks: Names()) -> Data:
  match x:
    case Y.Free{free, s, _}:
      Sp.And<Off(r, s), {Bool.or(Th.Names.has(ks, j), Th.Names.has(free, j)) == True{} : Bool}>

def or_move(a: Bool, b: Bool, -c: Bool, h: {Bool.or(Bool.or(a, b), c) == True{} : Bool}) -> {Bool.or(b, Bool.or(a, c)) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      h

def drop_if(b: Bool, +k: Name(), +j: Name(), -c: Bool, -d: Bool, +r: Names(), hr: {Th.Names.has(r, k) == False{} : Bool}, hj: {Th.Names.has(r, j) == True{} : Bool}, e: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Bool.or(Bool.or(b, c), d) == True{} : Bool}) -> {Bool.or(c, d) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({Bool.or(c, d) == True{} : Bool}, Equal.trans(Bool, True{}, Th.Names.has(r, k), False{}, Equal.trans(Bool, True{}, Th.Names.has(r, j), Th.Names.has(r, k), Equal.sym(Bool, Th.Names.has(r, j), True{}, hj),
        Equal.cong(Name(), Bool, u => Th.Names.has(r, u), j, k, Equal.sym(Name(), k, j, Np.name.eq(k, j, e)))), hr))
    case False{}:
      h

def no_two(a: Bool, -b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} == False{} : Bool}, ha)
    case False{}:
      hb

def hit_in(m: Bool, +k: Name(), +js: Names(), +s: Marks(), +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +o: Off(r, s), +ejs: {js == Y.Refs.list(Nm.Trie.get(Names(), k, refs)) : Names()}, +em: {Th.Names.has(r, k) == m : Bool},
  h: {Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)) == True{} : Bool}) -> {Th.Names.has(r, k) == False{} : Bool}:
  match m:
    case True{}:
      K.ft({Th.Names.has(r, k) == False{} : Bool}, Equal.trans(Bool, True{}, Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)), False{}, Equal.sym(Bool, Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)), True{}, h),
        no_two(Y.Marks.has(k, s), Y.Names.meet(js, s), off_at(r, s, k, o, em), meet_no(js, r, s, o, (%Equal.sym(Names(), js, Y.Refs.list(Nm.Trie.get(Names(), k, refs)), ejs) : O.In(_, r); inner_at(r, r, refs, k, i, em))))))
    case False{}:
      em

def one_step(b: Bool, +k: Name(), +js: Names(), +free: Names(), +s: Marks(), +more: Bool, +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Name(), +rest: Names(), +hj: {Th.Names.has(r, j) == True{} : Bool}, +ejs: {js == Y.Refs.list(Nm.Trie.get(Names(), k, refs)) : Names()},
  eb: {Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)) == b : Bool}, x: Holds(Y.Free{free, s, more}, r, j, Con{k, rest})) -> Holds(Y.Free.if(b, k, Y.Free{free, s, more}), r, j, rest):
  match b x:
    case True{} Sp.And{+o, h}:
      +no = hit_in(Th.Names.has(r, k), k, js, s, r, refs, i, o, ejs, {==}, eb)
      Sp.And{off_put(r, k, s, o, no), drop_if(Sd.Name.is_eq(k, j), k, j, Th.Names.has(rest, j), Th.Names.has(free, j), r, no, hj, {==}, h)}
    case False{} Sp.And{o, h}:
      Sp.And{o, or_move(Sd.Name.is_eq(k, j), Th.Names.has(rest, j), Th.Names.has(free, j), h)}

def step(x: Y.Free, +k: Name(), +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Name(), +rest: Names(), +hj: {Th.Names.has(r, j) == True{} : Bool}, h: Holds(x, r, j, Con{k, rest})) ->
  Holds(Y.Free.if(Y.Free.hit(x, k, Y.Refs.list(Nm.Trie.get(Names(), k, refs))), k, x), r, j, rest):
  match x:
    case Y.Free{+free, +s, +more}:
      +js = Y.Refs.list(Nm.Trie.get(Names(), k, refs))
      one_step(Bool.or(Y.Marks.has(k, s), Y.Names.meet(js, s)), k, js, free, s, more, r, refs, i, j, rest, hj, {==}, {==}, h)

def pass(ks: Names(), +x: Y.Free, +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Name(), +hj: {Th.Names.has(r, j) == True{} : Bool}, h: Holds(x, r, j, ks)) -> Holds(Y.Free.pass(ks, refs, x), r, j, Nil{}):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      pass(rest, Y.Free.if(Y.Free.hit(x, k, Y.Refs.list(Nm.Trie.get(Names(), k, refs))), k, x), r, refs, i, j, hj, step(x, k, r, refs, i, j, rest, hj, h))

def or_false(a: Bool, h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or_none(a: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, False{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def close(n: Nat, x: Y.Free, +r: Names(), +refs: Refs(), +i: Inner(r, r, refs), +j: Name(), +hj: {Th.Names.has(r, j) == True{} : Bool}, h: Holds(x, r, j, Nil{})) -> {Th.Names.has(Y.Free.close(n, x, refs), j) == True{} : Bool}:
  match n x h:
    case 0n Y.Free{_, _, _} Sp.And{_, h}:
      h
    case 1n+_ Y.Free{_, _, False{}} Sp.And{_, h}:
      h
    case 1n++m Y.Free{+free, +s, True{}} Sp.And{+o, h}:
      close(m, Y.Free.pass(free, refs, Y.Free{Nil{}, s, False{}}), r, refs, i, j, hj, pass(free, Y.Free{Nil{}, s, False{}}, r, refs, i, j, hj, Sp.And{o, or_none(Th.Names.has(free, j), h)}))

# a name of r that is asked for is free
def free_has(x: Y.Index, +all: Names(), +s: Marks(), +r: Names(), +i: Inner(r, r, Re.Ix.refs(x)), +j: Name(), +hj: {Th.Names.has(r, j) == True{} : Bool}, +ha: {Th.Names.has(all, j) == True{} : Bool}, +o: Off(r, s)) -> {Th.Names.has(Y.Index.free(x, all, s), j) == True{} : Bool}:
  match x:
    case Y.Index{+refs, _}:
      close(List.length(&2, Name(), all), Y.Free{all, s, True{}}, r, refs, i, j, hj, Sp.And{o, ha})

# What rests on a hole
# --------------------

def over_if(b: Bool, c: Bool, +k: Name(), +s: Marks(), +r: Names(), ec: {Th.Names.has(r, k) == c : Bool}, h: {c == True{} : Bool} -> {b == True{} : Bool}, o: Off(r, s)) -> Off(r, V.Names.over.if(b, k, s)):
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
        y => (%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(free)), Th.Names.has(free, k), Ck.marks(free, k)) : {_ == True{} : Bool}; free_has(x, all, s, r, i, k, y, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), ha), o)),
        over_off(rest, x, all, s, r, i, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), ha), o))

# the names of ks are not marked for a list that has no one of them
def not_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def off_marks(r: Names(), +open: Names(), +h: {Sl.Names.apart(r, open) == True{} : Bool}) -> Off(r, V.Marks.of(open)):
  match r:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      ((%Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(open)), Th.Names.has(open, k), Ck.marks(open, k)) : {_ == False{} : Bool}; not_true(Th.Names.has(open, k), K.and.l(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h))),
        off_marks(rest, open, K.and.r(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h)))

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

def ns_in(+T: Bk.Term, +v: Bk.Term, +r: Names(), hT: {Sl.Term.within(T, r) == True{} : Bool}, hv: {Sl.Term.within(v, r) == True{} : Bool}) -> O.In(Re.Ns(T, v), r):
  sn_in(T, Re.Sn(v, Nil{}), r, hT, sn_in(v, Nil{}, r, hv, {==}))

def spec_step(b: Bool, c: Bool, +n: Name(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Defs(), +m: Re.Found(), +r: Names(), ec: {Th.Names.has(r, n) == c : Bool}, eb: {Sd.Name.is_eq(n, k) == b : Bool}, hk: {Th.Names.has(r, k) == True{} : Bool},
  h: {Sl.Defs.within(D.Defs.keep.if(c, Bk.Def{n, T, v, o}, kept), r) == True{} : Bool}, go: {Sl.Defs.within(kept, r) == True{} : Bool} -> O.In(Y.Refs.list(m), r)) -> O.In(Y.Refs.list(Re.Spec.if(b, Re.Ns(T, v), m)), r):
  match b c:
    case True{} True{}:
      +h = h
      +w = K.and.l(Bool.and(Sl.Term.within(T, r), Sl.Term.within(v, r)), Sl.Defs.within(kept, r), h)
      Re.join_in(Re.Ns(T, v), Y.Refs.list(m), r, ns_in(T, v, r, K.and.l(Sl.Term.within(T, r), Sl.Term.within(v, r), w), K.and.r(Sl.Term.within(T, r), Sl.Term.within(v, r), w)), go(K.and.r(Bool.and(Sl.Term.within(T, r), Sl.Term.within(v, r)), Sl.Defs.within(kept, r), h)))
    case True{} False{}:
      K.ft(O.In(Re.Join(Re.Ns(T, v), Y.Refs.list(m)), r), Equal.trans(Bool, True{}, Th.Names.has(r, n), False{}, Equal.sym(Bool, Th.Names.has(r, n), True{}, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb)) : {Th.Names.has(r, _) == True{} : Bool}; hk)), ec))
    case False{} True{}:
      go(K.and.r(Bool.and(Sl.Term.within(T, r), Sl.Term.within(v, r)), Sl.Defs.within(kept, r), h))
    case False{} False{}:
      go(h)

def spec_in(ds: Defs(), +r: Names(), +k: Name(), +hk: {Th.Names.has(r, k) == True{} : Bool}, h: {Sl.Defs.within(D.Defs.keep(ds, r), r) == True{} : Bool}) -> O.In(Y.Refs.list(Re.Spec(ds, k)), r):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      spec_step(Sd.Name.is_eq(n, k), Th.Names.has(r, n), n, k, T, v, o, D.Defs.keep(rest, r), Re.Spec(rest, k), r, {==}, {==}, hk, h, y => spec_in(rest, r, k, hk, y))

def inner(ls: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +hl: O.In(ls, r), +h: {Sl.Defs.within(D.Defs.keep(ds, r), r) == True{} : Bool}) -> Inner(ls, r, Re.Ix.refs(Sh.Shelf.x(x))):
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

def there_apart(r: Names(), +open: Names(), +x: Y.Index, +h: {Sl.Names.apart(r, open) == True{} : Bool}) -> {Sl.Names.apart(r, V.Names.there(open, x)) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Th.Names.has(V.Names.there(open, x), k), False{}, there_has(open, x, k, not_true(Th.Names.has(open, k), K.and.l(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h)))) :
        {Bool.and(Bool.not(_), Sl.Names.apart(rest, V.Names.there(open, x))) == True{} : Bool}
      there_apart(rest, open, x, K.and.r(Bool.not(Th.Names.has(open, k)), Sl.Names.apart(rest, open), h))

# no name of a closed list, in which each hole has no def, rests on a hole
def over_there(open: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +ap: {Sl.Names.apart(r, V.Names.there(open, Sh.Shelf.x(x))) == True{} : Bool}, +h: {Sl.Defs.within(D.Defs.keep(ds, r), r) == True{} : Bool}) -> Off(r, V.Open.over(open, x)):
  match open:
    case Nil{}:
      off_empty(r)
    case Con{+k, +rest}:
      +all = Sl.Defs.names(Sh.Shelf.defs(x))
      over_off(all, Sh.Shelf.x(x), all, V.Marks.of(V.Names.there(Con{k, rest}, Sh.Shelf.x(x))), r, inner(r, x, ds, sf, r, O.in_self(r), h), O.in_self(all), off_marks(r, V.Names.there(Con{k, rest}, Sh.Shelf.x(x)), ap))

# no name of a closed list without holes rests on a hole
def open_over(+open: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +h: {Sl.Defs.within(D.Defs.keep(ds, r), r) == True{} : Bool}) -> Off(r, V.Open.over(open, x)):
  over_there(open, x, ds, sf, r, there_apart(r, open, Sh.Shelf.x(x), ap), h)

# so a question for some of them rests on no hole
def not_holed(+ks: Names(), +open: Names(), +x: Sh.Shelf, +ds: Defs(), +sf: Sp.Shelf.For<x, ds>, +r: Names(), +hk: O.In(ks, r), +ap: {Sl.Names.apart(r, open) == True{} : Bool}, +h: {Sl.Defs.within(D.Defs.keep(ds, r), r) == True{} : Bool}) -> {Y.Names.meet(ks, V.Open.over(open, x)) == False{} : Bool}:
  meet_no(ks, r, V.Open.over(open, x), open_over(open, x, ds, sf, r, ap, h), hk)
