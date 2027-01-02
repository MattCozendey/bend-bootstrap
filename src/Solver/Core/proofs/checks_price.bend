import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/nat.bend as Nn
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./conv_open.bend as Co
import ./solver_check.bend as Ck
import ./solver_hints.bend as H
import ./solver_loop.bend as Lp
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/lin.bend as Slin
import ./terms.bend as Te

# What a run costs
# ================
#
# One unit for each name of its part. A part has each name once, and each one is of a def, so it has no more names than
# the defs of the part that a question rests on.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Has(a: Names(), k: Name()) -> Data:
  K.Yes(Th.Names.has(a, k))

def Le(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_le(a, b))

# Each name once
# --------------

def Once(ks: Names()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, +rest}:
      Bool.and(Te.not.of2(rest, k), Once(rest))

type Fine<-m: Maybe<&2, Y.Seen>> is Data:
  Fine.none{e: {m == None{} : Maybe<&2, Y.Seen>}}
  Fine.some{r: Names(), s: Nm.Trie<Bool>, e: {m == Some{Y.Seen{r, s}} : Maybe<&2, Y.Seen>}, o: K.Yes(Once(r))}

def Lists() -> Data:
  List<&2, List<&2, Word(8n)>>

def go_fine(n: Nat, todo: Names(), +out: Names(), +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +ho: K.Yes(Once(out))) -> Fine<Y.Reach.go(n, Y.Reach{todo, Y.Seen{out, V.Marks.of(out)}}, refs)>:
  match n todo:
    case _ Nil{}:
      Fine.some{out, V.Marks.of(out), {==}, ho}
    case 0n Con{_, _}:
      Fine.none{{==}}
    case 1n++m Con{+k, +more}:
      +t2 = go_fine(m, more, out, refs, ho)
      -t1: Y.Seen = Y.Seen{out, V.Marks.of(out)}
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(out)), Th.Names.has(out, k), Ck.marks(out, k)) : Fine<Y.Reach.go(m, Y.Reach.if(_, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), k, more, t1), refs)>
      By.bool.of(Th.Names.has(out, k), b => Fine<Y.Reach.go(m, Y.Reach.if(b, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), k, more, t1), refs)>, eb => By.maybe(Lists(), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), m2 => Fine<Y.Reach.go(m, Y.Reach.if(True{}, m2, k, more, t1), refs)>, t2, _ => t2), eb => By.maybe(Lists(), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), m2 => Fine<Y.Reach.go(m, Y.Reach.if(False{}, m2, k, more, t1), refs)>, t2, js => go_fine(m, List.append(&2, List<&2, Word(8n)>, js, more), Con{k, out}, refs, (%Equal.sym(Bool, Th.Names.has(out, k), False{}, eb) : K.Yes(Bool.and(Bool.not(_), Once(out))); ho))))

def Seen.once(m: Maybe<&2, Y.Seen>) -> Bool:
  match m:
    case Some{Y.Seen{r, _}}:
      Once(r)
    case None{}:
      False{}

def part_seen(-ds: Defs(), -ks: Names(), -m: Maybe<&2, Y.Seen>, -rest: Unit -> V.Part, r: Lp.Reached<ds, ks, m>, f: Fine<m>) -> K.Yes(Once(Sp.Part.ks(V.Part.seen(m, rest)))):
  match r:
    case Lp.Reached{+r, +e, _, _}:
      -t1: Y.Seen = Y.Seen{r, V.Marks.of(r)}
      %Equal.sym(Maybe<&2, Y.Seen>, m, Some{t1}, e) : K.Yes(Once(Sp.Part.ks(V.Part.seen(_, rest))))
      {\{Fine.none: e2 => K.none.some(Y.Seen, K.Yes(Once(r)), t1, (%e2 : {_ == Some{t1} : Maybe<&2, Y.Seen>}; e)); \{Fine.some: r2 => s => e2 => o => Equal.trans(Bool, Once(r), Seen.once(m), True{}, (%Equal.sym(Maybe<&2, Y.Seen>, m, Some{t1}, e) : {Seen.once(Some{t1}) == Seen.once(_) : Bool}; {==}), (%Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r2, s}}, e2) : K.Yes(Seen.once(_)); o)); \{}}} : @f2: Fine<m> -> K.Yes(Once(r))}(f)

# So many names are no more than the names of a list that has them all
# --------------------------------------------------------------------

def Drop.if(b: Bool, n: Name(), +rest: Names(), out: Names()) -> Names():
  match b:
    case True{}:
      rest
    case False{}:
      Con{n, out}

def Drop(m: Names(), +k: Name()) -> Names():
  match m:
    case Nil{}:
      m
    case Con{+n, +rest}:
      Drop.if(Sd.Name.is_eq(n, k), n, rest, Drop(rest, k))

def drop_len(m: Names(), +k: Name(), h: Has(m, k)) -> {1n+Sd.Names.len(Drop(m, k)) == Sd.Names.len(m) : Nat}:
  match m:
    case Nil{}:
      K.ff({1n+0n == 0n : Nat}, h)
    case Con{+n, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => @h2: K.Yes(Te.or.of2(b, rest, k)) -> {1n+Sd.Names.len(Drop.if(b, n, rest, Drop(rest, k))) == 1n+Sd.Names.len(rest) : Nat}, h2 => {==}, h2 => (%drop_len(rest, k, h2) : {1n+1n+Sd.Names.len(Drop(rest, k)) == 1n+_ : Nat}; {==}))(h)

def drop_has(m: Names(), +k: Name(), +j: Name(), +no: K.No(Sd.Name.is_eq(k, j)), h: Has(m, j)) -> Has(Drop(m, k), j):
  match m:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +t1 = Sd.Name.is_eq(n, j)
      By.bool.of(Sd.Name.is_eq(n, k), b => @h2: K.Yes(Te.or.has3(n, j, rest)) -> Has(Drop.if(b, n, rest, Drop(rest, k)), j), +eb => By.bool.of(t1, a => @h2: K.Yes(Te.or.of2(a, rest, j)) -> Has(Drop.if(True{}, n, rest, Drop(rest, k)), j), +ea => h2 => K.ft(Has(rest, j), (%ea : {_ == False{} : Bool}; (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb)) : K.No(Sd.Name.is_eq(_, j)); no))), ea => h2 => h2), eb => By.bool.of(t1, a => @h2: K.Yes(Te.or.of2(a, rest, j)) -> Has(Drop.if(False{}, n, rest, Drop(rest, k)), j), +ea => h2 => (%Equal.sym(Bool, t1, True{}, ea) : K.Yes(Bool.or(_, Th.Names.has(Drop(rest, k), j))); {==}), ea => h2 => (%Equal.sym(Bool, t1, False{}, ea) : K.Yes(Bool.or(_, Th.Names.has(Drop(rest, k), j))); drop_has(rest, k, j, no, h2))))(h)

def drop_in(js: Names(), +m: Names(), +k: Name(), no: K.No(Th.Names.has(js, k)), +h: O.In(js, m)) -> O.In(js, Drop(m, k)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      -t1 = K.No(Th.Names.has(more, k))
      {\{Sp.And: a2 => b => K.and.i(Th.Names.has(Drop(m, k), j), Th.Names.within(more, Drop(m, k)), drop_has(m, k, j, Np.name.sym(j, k, a2), K.and.l(Th.Names.has(m, j), Th.Names.within(more, m), h)), drop_in(more, m, k, b, K.and.r(Th.Names.has(m, j), Th.Names.within(more, m), h))); \{}} : @no2: Sp.And<K.No(Sd.Name.is_eq(j, k)), t1> -> K.Yes(Bool.and(Th.Names.has(Drop(m, k), j), Th.Names.within(more, Drop(m, k))))}(By.bool(Sd.Name.is_eq(j, k), a => @h2: K.No(Te.or.of2(a, more, k)) -> Sp.And<K.No(a), t1>, h2 => K.ft(Sp.And<K.No(True{}), t1>, h2), h2 => Sp.And{{==}, h2})(no))

def few(ks: Names(), +m: Names(), +o: K.Yes(Once(ks)), +h: O.In(ks, m)) -> Le(Sd.Names.len(ks), Sd.Names.len(m)):
  match ks:
    case Nil{}:
      K.le.of_zero(Sd.Names.len(m))
    case Con{+k, +rest}:
      %drop_len(m, k, K.and.l(Th.Names.has(m, k), Th.Names.within(rest, m), h)) : Le(1n+Sd.Names.len(rest), _)
      few(rest, Drop(m, k), K.and.r(Te.not.of2(rest, k), Once(rest), o),
        drop_in(rest, m, k, By.bool(Th.Names.has(rest, k), b => @h2: K.Yes(Bool.not(b)) -> K.No(b), h2 => Equal.sym(Bool, False{}, True{}, h2), h2 => {==})(K.and.l(Te.not.of2(rest, k), Once(rest), o)), K.and.r(Th.Names.has(m, k), Th.Names.within(rest, m), h)))

# The names of a part are names of its defs
# -----------------------------------------

def names_len(ds: Defs()) -> {Sd.Names.len(Sl.Defs.names(ds)) == List.length(&2, Bk.Def, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %names_len(rest) : {1n+Sd.Names.len(Sl.Defs.names(rest)) == 1n+_ : Nat}
      {==}

def keep_has(ds: Defs(), +r: Names(), +k: Name(), +hr: Has(r, k), hd: Has(Sl.Defs.names(ds), k)) -> Has(Te.names.keep(ds, r), k):
  match ds:
    case Nil{}:
      hd
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +t1 = Sd.Name.is_eq(n, k)
      {\{True: \{True: eb2 => ea2 => hd2 => (%Equal.sym(Bool, t1, True{}, eb2) : K.Yes(Bool.or(_, Th.Names.has(Te.names.keep(rest, r), k))); {==}); \{False: eb2 => ea2 => hd2 => K.ft(Has(Te.names.keep(rest, r), k), (%ea2 : {True{} == _ : Bool}; Equal.sym(Bool, Th.Names.has(r, n), True{}, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb2)) : Has(r, _); hr)))); \{}}}; \{False: \{True: eb2 => ea2 => hd2 => (%Equal.sym(Bool, t1, False{}, eb2) : K.Yes(Bool.or(_, Th.Names.has(Te.names.keep(rest, r), k))); keep_has(rest, r, k, hr, hd2)); \{False: eb2 => ea2 => hd2 => keep_has(rest, r, k, hr, hd2); \{}}}; \{}}} : @b2: Bool -> @a2: Bool -> @eb2: {t1 == b2 : Bool} -> @ea2: {Th.Names.has(r, n) == a2 : Bool} -> @hd2: K.Yes(Bool.or(b2, Te.has.names(rest, k))) -> Has(Sl.Defs.names(Te.if.Def(a2, n, T, v, o, rest, r)), k)}(t1, Th.Names.has(r, n), {==}, {==}, hd)

def keep_in(js: Names(), +ds: Defs(), +r: Names(), +hr: O.In(js, r), +hd: O.In(js, Sl.Defs.names(ds))) -> O.In(js, Te.names.keep(ds, r)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Th.Names.has(Te.names.keep(ds, r), j), Th.Names.within(more, Te.names.keep(ds, r)),
        keep_has(ds, r, j, K.and.l(Th.Names.has(r, j), Th.Names.within(more, r), hr), K.and.l(Te.has.names(ds, j), Te.within.names3(more, ds), hd)),
        keep_in(more, ds, r, K.and.r(Th.Names.has(r, j), Th.Names.within(more, r), hr), K.and.r(Te.has.names(ds, j), Te.within.names3(more, ds), hd)))

# the names of the part of ks are no more than the defs of the part r of the book
def part_few(+book: Defs(), +open: Names(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r)) ->
  Le(V.Part.size(V.Names.part(ks, x)), Te.length.of2(book, r)):
  +t1 = V.Names.part(ks, x)
  +ds = D.Defs.fill(book, open, w)
  %Equal.sym(Nat, V.Part.size(t1), Sd.Names.len(Sp.Part.ks(t1)), {\{V.Part: _ => _ => {==}; \{}} : @p2: V.Part -> {V.Part.size(p2) == Sd.Names.len(Sp.Part.ks(p2)) : Nat}}(t1)) : Le(_, Te.length.of2(book, r))
  %names_len(D.Defs.keep(book, r)) : Le(Sd.Names.len(Sp.Part.ks(t1)), _)
  few(Pt.C(x, ks), Te.names.keep(book, r), part_seen(ds, ks, Y.Index.reach(Sh.Shelf.x(x), ks), u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks))), Lp.reached(x, ds, sf, ks), {\{Y.Index: refs => n => go_fine(Nat.add(List.length(&2, List<&2, Word(8n)>, ks), n), ks, Nil{}, refs, {==}); \{}} : @x2: Y.Index -> Fine<Y.Index.reach(x2, ks)>}(Sh.Shelf.x(x))), keep_in(Pt.C(x, ks), book, r, hr, (%H.fill_names(book, open, w) : O.In(Pt.C(x, ks), _); Pt.known(x, ds, sf, ks))))

# The price
# ---------

# the most that a run costs with the part c, for any sizes
def Units(c: V.Part) -> Nat:
  Nat.add(U32.to_nat(V.Step.units(2n)), V.Part.size(c))

def step_less(step: Nat) -> K.Yes(U32.is_le(V.Step.units(step), V.Step.units(2n))):
  match step:
    case 0n:
      {==}
    case 1n:
      {==}
    case 1n+(1n+_):
      {==}
