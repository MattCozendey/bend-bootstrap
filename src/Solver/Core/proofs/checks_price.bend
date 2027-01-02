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
  {Th.Names.has(a, k) == True{} : Bool}

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Len(a: Names()) -> Nat:
  List.length(&2, Name(), a)

# Each name once
# --------------

def Once(ks: Names()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, +rest}:
      Bool.and(Bool.not(Th.Names.has(rest, k)), Once(rest))

type Fine<-m: Maybe<&2, Y.Seen>> is Data:
  Fine.none{e: {m == None{} : Maybe<&2, Y.Seen>}}
  Fine.some{r: Names(), s: Nm.Trie<Bool>, e: {m == Some{Y.Seen{r, s}} : Maybe<&2, Y.Seen>}, o: {Once(r) == True{} : Bool}}

def Lists() -> Data:
  List<&2, List<&2, Word(8n)>>

def go_fine(n: Nat, todo: Names(), +out: Names(), +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +ho: {Once(out) == True{} : Bool}) -> Fine<Y.Reach.go(n, Y.Reach{todo, Y.Seen{out, V.Marks.of(out)}}, refs)>:
  match n todo:
    case 0n Nil{}:
      Fine.some{out, V.Marks.of(out), {==}, ho}
    case 1n+_ Nil{}:
      Fine.some{out, V.Marks.of(out), {==}, ho}
    case 0n Con{_, _}:
      Fine.none{{==}}
    case 1n++m Con{+k, +more}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(out)), Th.Names.has(out, k), Ck.marks(out, k)) : Fine<Y.Reach.go(m, Y.Reach.if(_, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), k, more, Y.Seen{out, V.Marks.of(out)}), refs)>
      By.bool.of(Th.Names.has(out, k), b => Fine<Y.Reach.go(m, Y.Reach.if(b, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), k, more, Y.Seen{out, V.Marks.of(out)}), refs)>, eb => By.maybe(Lists(), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), m2 => Fine<Y.Reach.go(m, Y.Reach.if(True{}, m2, k, more, Y.Seen{out, V.Marks.of(out)}), refs)>, go_fine(m, more, out, refs, ho), _ => go_fine(m, more, out, refs, ho)), eb => By.maybe(Lists(), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), m2 => Fine<Y.Reach.go(m, Y.Reach.if(False{}, m2, k, more, Y.Seen{out, V.Marks.of(out)}), refs)>, go_fine(m, more, out, refs, ho), +js => go_fine(m, List.append(&2, List<&2, Word(8n)>, js, more), Con{k, out}, refs, (%Equal.sym(Bool, Th.Names.has(out, k), False{}, eb) : {Bool.and(Bool.not(_), Once(out)) == True{} : Bool}; ho))))

def Seen.once(m: Maybe<&2, Y.Seen>) -> Bool:
  match m:
    case Some{Y.Seen{r, _}}:
      Once(r)
    case None{}:
      False{}

def part_seen(-ds: Defs(), -ks: Names(), -m: Maybe<&2, Y.Seen>, -rest: Unit -> V.Part, r: Lp.Reached<ds, ks, m>, f: Fine<m>) -> {Once(Sp.Part.ks(V.Part.seen(m, rest))) == True{} : Bool}:
  match r:
    case Lp.Reached{+r, +e, _, _}:
      %Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e) : {Once(Sp.Part.ks(V.Part.seen(_, rest))) == True{} : Bool}
      {\{Fine.none: e2 => K.none.some(Y.Seen, {Once(r) == True{} : Bool}, Y.Seen{r, V.Marks.of(r)}, Equal.trans(Maybe<&2, Y.Seen>, None{}, m, Some{Y.Seen{r, V.Marks.of(r)}}, Equal.sym(Maybe<&2, Y.Seen>, m, None{}, e2), e)); \{Fine.some: r2 => s => e2 => o => Equal.trans(Bool, Once(r), Seen.once(m), True{}, Equal.cong(Maybe<&2, Y.Seen>, Bool, z => Seen.once(z), Some{Y.Seen{r, V.Marks.of(r)}}, m, Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e)), (%Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r2, s}}, e2) : {Seen.once(_) == True{} : Bool}; o)); \{}}} : @f2: Fine<m> -> {Once(r) == True{} : Bool}}(f)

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

def drop_len(m: Names(), +k: Name(), h: Has(m, k)) -> {1n+Len(Drop(m, k)) == Len(m) : Nat}:
  match m:
    case Nil{}:
      K.ff({1n+0n == 0n : Nat}, h)
    case Con{+n, +rest}:
      By.bool(Sd.Name.is_eq(n, k), b => @h2: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool} -> {1n+Len(Drop.if(b, n, rest, Drop(rest, k))) == 1n+Len(rest) : Nat}, h2 => {==}, h2 => Equal.cong(Nat, Nat, z => 1n+z, 1n+Len(Drop(rest, k)), Len(rest), drop_len(rest, k, h2)))(h)

def drop_has(m: Names(), +k: Name(), +j: Name(), +no: {Sd.Name.is_eq(k, j) == False{} : Bool}, h: Has(m, j)) -> Has(Drop(m, k), j):
  match m:
    case Nil{}:
      h
    case Con{+n, +rest}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @h2: {Bool.or(Sd.Name.is_eq(n, j), Th.Names.has(rest, j)) == True{} : Bool} -> Has(Drop.if(b, n, rest, Drop(rest, k)), j), +eb => By.bool.of(Sd.Name.is_eq(n, j), a => @h2: {Bool.or(a, Th.Names.has(rest, j)) == True{} : Bool} -> Has(Drop.if(True{}, n, rest, Drop(rest, k)), j), +ea => h2 => K.ft(Has(rest, j), Equal.trans(Bool, True{}, Sd.Name.is_eq(n, j), False{}, Equal.sym(Bool, Sd.Name.is_eq(n, j), True{}, ea), (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb)) : {Sd.Name.is_eq(_, j) == False{} : Bool}; no))), +ea => h2 => h2), +eb => By.bool.of(Sd.Name.is_eq(n, j), a => @h2: {Bool.or(a, Th.Names.has(rest, j)) == True{} : Bool} -> Has(Drop.if(False{}, n, rest, Drop(rest, k)), j), +ea => h2 => (%Equal.sym(Bool, Sd.Name.is_eq(n, j), True{}, ea) : {Bool.or(_, Th.Names.has(Drop(rest, k), j)) == True{} : Bool}; {==}), +ea => h2 => (%Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, ea) : {Bool.or(_, Th.Names.has(Drop(rest, k), j)) == True{} : Bool}; drop_has(rest, k, j, no, h2))))(h)

def drop_in(js: Names(), +m: Names(), +k: Name(), no: {Th.Names.has(js, k) == False{} : Bool}, +h: O.In(js, m)) -> O.In(js, Drop(m, k)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      {\{Sp.And: a2 => b => K.and.i(Th.Names.has(Drop(m, k), j), Th.Names.within(more, Drop(m, k)), drop_has(m, k, j, Np.name.sym(j, k, a2), K.and.l(Th.Names.has(m, j), Th.Names.within(more, m), h)), drop_in(more, m, k, b, K.and.r(Th.Names.has(m, j), Th.Names.within(more, m), h))); \{}} : @no2: Sp.And<{Sd.Name.is_eq(j, k) == False{} : Bool}, {Th.Names.has(more, k) == False{} : Bool}> -> {Bool.and(Th.Names.has(Drop(m, k), j), Th.Names.within(more, Drop(m, k))) == True{} : Bool}}(By.bool(Sd.Name.is_eq(j, k), a => @h2: {Bool.or(a, Th.Names.has(more, k)) == False{} : Bool} -> Sp.And<{a == False{} : Bool}, {Th.Names.has(more, k) == False{} : Bool}>, h2 => K.ft(Sp.And<{True{} == False{} : Bool}, {Th.Names.has(more, k) == False{} : Bool}>, h2), h2 => Sp.And{{==}, h2})(no))

def few(ks: Names(), +m: Names(), +o: {Once(ks) == True{} : Bool}, +h: O.In(ks, m)) -> Le(Len(ks), Len(m)):
  match ks:
    case Nil{}:
      K.le.of_zero(Len(m))
    case Con{+k, +rest}:
      %drop_len(m, k, K.and.l(Th.Names.has(m, k), Th.Names.within(rest, m), h)) : Le(1n+Len(rest), _)
      few(rest, Drop(m, k), K.and.r(Bool.not(Th.Names.has(rest, k)), Once(rest), o),
        drop_in(rest, m, k, By.bool(Th.Names.has(rest, k), b => @h2: {Bool.not(b) == True{} : Bool} -> {b == False{} : Bool}, h2 => Equal.sym(Bool, False{}, True{}, h2), h2 => {==})(K.and.l(Bool.not(Th.Names.has(rest, k)), Once(rest), o)), K.and.r(Th.Names.has(m, k), Th.Names.within(rest, m), h)))

# The names of a part are names of its defs
# -----------------------------------------

def names_len(ds: Defs()) -> {Len(Sl.Defs.names(ds)) == List.length(&2, Bk.Def, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(Sl.Defs.names(rest)), List.length(&2, Bk.Def, rest), names_len(rest))

def keep_has(ds: Defs(), +r: Names(), +k: Name(), +hr: Has(r, k), hd: Has(Sl.Defs.names(ds), k)) -> Has(Sl.Defs.names(D.Defs.keep(ds, r)), k):
  match ds:
    case Nil{}:
      hd
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      {\{True: \{True: eb2 => ea2 => hd2 => (%Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb2) : {Bool.or(_, Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, r)), k)) == True{} : Bool}; {==}); \{False: eb2 => ea2 => hd2 => K.ft(Has(Sl.Defs.names(D.Defs.keep(rest, r)), k), Equal.trans(Bool, True{}, Th.Names.has(r, n), False{}, Equal.sym(Bool, Th.Names.has(r, n), True{}, (%Equal.sym(Name(), n, k, Np.name.eq(n, k, eb2)) : Has(r, _); hr)), ea2)); \{}}}; \{False: \{True: eb2 => ea2 => hd2 => (%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb2) : {Bool.or(_, Th.Names.has(Sl.Defs.names(D.Defs.keep(rest, r)), k)) == True{} : Bool}; keep_has(rest, r, k, hr, hd2)); \{False: eb2 => ea2 => hd2 => keep_has(rest, r, k, hr, hd2); \{}}}; \{}}} : @b2: Bool -> @a2: Bool -> @eb2: {Sd.Name.is_eq(n, k) == b2 : Bool} -> @ea2: {Th.Names.has(r, n) == a2 : Bool} -> @hd2: {Bool.or(b2, Th.Names.has(Sl.Defs.names(rest), k)) == True{} : Bool} -> Has(Sl.Defs.names(D.Defs.keep.if(a2, Bk.Def{n, T, v, o}, D.Defs.keep(rest, r))), k)}(Sd.Name.is_eq(n, k), Th.Names.has(r, n), {==}, {==}, hd)

def keep_in(js: Names(), +ds: Defs(), +r: Names(), +hr: O.In(js, r), +hd: O.In(js, Sl.Defs.names(ds))) -> O.In(js, Sl.Defs.names(D.Defs.keep(ds, r))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, r)), j), Th.Names.within(more, Sl.Defs.names(D.Defs.keep(ds, r))),
        keep_has(ds, r, j, K.and.l(Th.Names.has(r, j), Th.Names.within(more, r), hr), K.and.l(Th.Names.has(Sl.Defs.names(ds), j), Th.Names.within(more, Sl.Defs.names(ds)), hd)),
        keep_in(more, ds, r, K.and.r(Th.Names.has(r, j), Th.Names.within(more, r), hr), K.and.r(Th.Names.has(Sl.Defs.names(ds), j), Th.Names.within(more, Sl.Defs.names(ds)), hd)))

# the names of the part of ks are no more than the defs of the part r of the book
def part_few(+book: Defs(), +open: Names(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Names(), +r: Names(), +hr: O.In(Pt.C(x, ks), r)) ->
  Le(V.Part.size(V.Names.part(ks, x)), List.length(&2, Bk.Def, D.Defs.keep(book, r))):
  +ds = D.Defs.fill(book, open, w)
  %Equal.sym(Nat, V.Part.size(V.Names.part(ks, x)), Len(Sp.Part.ks(V.Names.part(ks, x))), {\{V.Part: _ => _ => {==}; \{}} : @p2: V.Part -> {V.Part.size(p2) == Len(Sp.Part.ks(p2)) : Nat}}(V.Names.part(ks, x))) : Le(_, List.length(&2, Bk.Def, D.Defs.keep(book, r)))
  %names_len(D.Defs.keep(book, r)) : Le(Len(Sp.Part.ks(V.Names.part(ks, x))), _)
  few(Pt.C(x, ks), Sl.Defs.names(D.Defs.keep(book, r)), part_seen(ds, ks, Y.Index.reach(Sh.Shelf.x(x), ks), u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks))), Lp.reached(x, ds, sf, ks), {\{Y.Index: +refs => +n => go_fine(Nat.add(List.length(&2, List<&2, Word(8n)>, ks), n), ks, Nil{}, refs, {==}); \{}} : @x2: Y.Index -> Fine<Y.Index.reach(x2, ks)>}(Sh.Shelf.x(x))), keep_in(Pt.C(x, ks), book, r, hr, (%H.fill_names(book, open, w) : O.In(Pt.C(x, ks), _); Pt.known(x, ds, sf, ks))))

# The price
# ---------

# the most that a run costs with the part c, for any sizes
def Units(c: V.Part) -> Nat:
  Nat.add(U32.to_nat(V.Step.units(2n)), V.Part.size(c))

def sub_less(a: Nat, b: Nat) -> Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      K.le.of_zero(0n)
    case 1n++a 0n:
      K.le.refl(1n+a)
    case 1n++a 1n++b:
      K.le.trans(Nat.sub(a, b), a, 1n+a, sub_less(a, b), K.le.succ(a, a, K.le.refl(a)))

def step_less(step: Nat) -> {U32.is_le(V.Step.units(step), V.Step.units(2n)) == True{} : Bool}:
  match step:
    case 0n:
      {==}
    case 1n:
      {==}
    case 1n+(1n+_):
      {==}

def two_less(a: Nat, +b: Nat, c: Nat, +d: Nat, h: Le(a, c), +g: Le(b, d)) -> Le(Nat.add(a, b), Nat.add(c, d)):
  match a c:
    case 0n 0n:
      g
    case 0n 1n++c:
      K.le.trans(b, Nat.add(c, d), 1n+Nat.add(c, d), two_less(0n, b, c, d, K.le.of_zero(c), g), K.le.succ(Nat.add(c, d), Nat.add(c, d), K.le.refl(Nat.add(c, d))))
    case 1n+a 0n:
      K.ff(Le(1n+Nat.add(a, b), d), h)
    case 1n+a 1n+c:
      two_less(a, b, c, d, h, g)

# the price of the run of a part, whatever is known already
def run_less(+step: Nat, +p: V.Part, +old: V.Part) -> Le(U32.to_nat(U32.add(V.Step.units(step), V.Part.units(p, old))), Units(p)):
  +a = V.Step.units(step)
  +n = Nat.sub(V.Part.size(p), V.Part.size(old))
  +an = U32.to_nat(a)
  %Equal.sym(U32, U32.add(a, U32.from_nat(n)), U32.from_nat(Nat.add(n, an)), Co.add_nat(a, n)) : Le(U32.to_nat(_), Units(p))
  K.le.trans(U32.to_nat(U32.from_nat(Nat.add(n, an))), Nat.add(n, an), Units(p), Nn.bits.le(Nat.add(n, an)),
    (%K.add.comm(an, n) : Le(_, Units(p)); two_less(an, n, U32.to_nat(V.Step.units(2n)), V.Part.size(p), Q.le.nat(a, V.Step.units(2n), step_less(step)), sub_less(V.Part.size(p), V.Part.size(old)))))
