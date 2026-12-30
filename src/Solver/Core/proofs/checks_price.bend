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
import ./ctx.bend as Ctx

# What a run costs
# ================
#
# One unit for each name of its part. A part has each name once, and each one is of a def, so it has no more names than
# the defs of the part that a question rests on.

def Has(a: Ctx.Names(), k: Ctx.Name()) -> Data:
  {Th.Names.has(a, k) == True{} : Bool}

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Len(a: Ctx.Names()) -> Nat:
  List.length(&2, Ctx.Name(), a)

# Each name once
# --------------

def Once(ks: Ctx.Names()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, +rest}:
      Bool.and(Bool.not(Th.Names.has(rest, k)), Once(rest))

type Fine<-m: Maybe<&2, Y.Seen>> is Data:
  Fine.none{e: {m == None{} : Maybe<&2, Y.Seen>}}
  Fine.some{r: Ctx.Names(), s: Nm.Trie<Bool>, e: {m == Some{Y.Seen{r, s}} : Maybe<&2, Y.Seen>}, o: {Once(r) == True{} : Bool}}

def Lists() -> Data:
  List<&2, List<&2, Word(8n)>>

def go_if(b: Bool, m: Maybe<&2, Lists()>, +n: Nat, +k: Ctx.Name(), +more: Ctx.Names(), +out: Ctx.Names(), +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, eb: {Th.Names.has(out, k) == b : Bool}, +ho: {Once(out) == True{} : Bool},
  go: @+todo: Ctx.Names() -> @+out: Ctx.Names() -> {Once(out) == True{} : Bool} -> Fine<Y.Reach.go(n, Y.Reach{todo, Y.Seen{out, V.Marks.of(out)}}, refs)>) ->
  Fine<Y.Reach.go(n, Y.Reach.if(b, m, k, more, Y.Seen{out, V.Marks.of(out)}), refs)>:
  match b m:
    case False{} Some{+js}:
      go(List.append(&2, List<&2, Word(8n)>, js, more), Con{k, out}, (%Equal.sym(Bool, Th.Names.has(out, k), False{}, eb) : {Bool.and(Bool.not(_), Once(out)) == True{} : Bool}; ho))
    case False{} None{}:
      go(more, out, ho)
    case True{} _:
      go(more, out, ho)

def go_fine(n: Nat, todo: Ctx.Names(), +out: Ctx.Names(), +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +ho: {Once(out) == True{} : Bool}) -> Fine<Y.Reach.go(n, Y.Reach{todo, Y.Seen{out, V.Marks.of(out)}}, refs)>:
  match n todo:
    case 0n Nil{}:
      Fine.some{out, V.Marks.of(out), {==}, ho}
    case 1n+_ Nil{}:
      Fine.some{out, V.Marks.of(out), {==}, ho}
    case 0n Con{_, _}:
      Fine.none{{==}}
    case 1n++m Con{+k, +more}:
      %Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(out)), Th.Names.has(out, k), Ck.marks(out, k)) : Fine<Y.Reach.go(m, Y.Reach.if(_, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), k, more, Y.Seen{out, V.Marks.of(out)}), refs)>
      go_if(Th.Names.has(out, k), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, refs), m, k, more, out, refs, {==}, ho, +td => +ou => +h => go_fine(m, td, ou, refs, h))

def Seen.once(m: Maybe<&2, Y.Seen>) -> Bool:
  match m:
    case Some{Y.Seen{r, _}}:
      Once(r)
    case None{}:
      False{}

def seen_once(-r: Ctx.Names(), -m: Maybe<&2, Y.Seen>, e: {m == Some{Y.Seen{r, V.Marks.of(r)}} : Maybe<&2, Y.Seen>}, f: Fine<m>) -> {Once(r) == True{} : Bool}:
  match f:
    case Fine.none{e2}:
      K.none.some(Y.Seen, {Once(r) == True{} : Bool}, Y.Seen{r, V.Marks.of(r)}, Equal.trans(Maybe<&2, Y.Seen>, None{}, m, Some{Y.Seen{r, V.Marks.of(r)}}, Equal.sym(Maybe<&2, Y.Seen>, m, None{}, e2), e))
    case Fine.some{r2, s, e2, o}:
      Equal.trans(Bool, Once(r), Seen.once(m), True{}, Equal.cong(Maybe<&2, Y.Seen>, Bool, z => Seen.once(z), Some{Y.Seen{r, V.Marks.of(r)}}, m, Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e)),
        (%Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r2, s}}, e2) : {Seen.once(_) == True{} : Bool}; o))

def part_seen(-ds: Ctx.Defs(), -ks: Ctx.Names(), -m: Maybe<&2, Y.Seen>, -rest: Unit -> V.Part, r: Lp.Reached<ds, ks, m>, f: Fine<m>) -> {Once(Sp.Part.ks(V.Part.seen(m, rest))) == True{} : Bool}:
  match r:
    case Lp.Reached{+r, +e, _, _}:
      %Equal.sym(Maybe<&2, Y.Seen>, m, Some{Y.Seen{r, V.Marks.of(r)}}, e) : {Once(Sp.Part.ks(V.Part.seen(_, rest))) == True{} : Bool}
      seen_once(r, m, e, f)

def index_fine(x: Y.Index, +ks: Ctx.Names()) -> Fine<Y.Index.reach(x, ks)>:
  match x:
    case Y.Index{+refs, +n}:
      go_fine(Nat.add(List.length(&2, List<&2, Word(8n)>, ks), n), ks, Nil{}, refs, {==})

# a part has each name once
def part_once(+x: Sh.Shelf, +ds: Ctx.Defs(), +sf: Sp.Shelf.For<x, ds>, +ks: Ctx.Names()) -> {Once(Sp.Part.ks(V.Names.part(ks, x))) == True{} : Bool}:
  part_seen(ds, ks, Y.Index.reach(Sh.Shelf.x(x), ks), u => V.Part.of(Y.Rest.names(Sh.Shelf.defs(x), V.Marks.of(ks))), Lp.reached(x, ds, sf, ks), index_fine(Sh.Shelf.x(x), ks))

# So many names are no more than the names of a list that has them all
# --------------------------------------------------------------------

def Drop.if(b: Bool, n: Ctx.Name(), +rest: Ctx.Names(), out: Ctx.Names()) -> Ctx.Names():
  match b:
    case True{}:
      rest
    case False{}:
      Con{n, out}

def Drop(m: Ctx.Names(), +k: Ctx.Name()) -> Ctx.Names():
  match m:
    case Nil{}:
      Nil{}
    case Con{+n, +rest}:
      Drop.if(Sd.Name.is_eq(n, k), n, rest, Drop(rest, k))

def len_if(b: Bool, -n: Ctx.Name(), -rest: Ctx.Names(), +out: Ctx.Names(), -has: Bool, h: {Bool.or(b, has) == True{} : Bool}, go: {has == True{} : Bool} -> {1n+Len(out) == Len(rest) : Nat}) -> {1n+Len(Drop.if(b, n, rest, out)) == 1n+Len(rest) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, z => 1n+z, 1n+Len(out), Len(rest), go(h))

def drop_len(m: Ctx.Names(), +k: Ctx.Name(), h: Has(m, k)) -> {1n+Len(Drop(m, k)) == Len(m) : Nat}:
  match m:
    case Nil{}:
      K.ff({1n+0n == 0n : Nat}, h)
    case Con{+n, +rest}:
      len_if(Sd.Name.is_eq(n, k), n, rest, Drop(rest, k), Th.Names.has(rest, k), h, g => drop_len(rest, k, g))

def has_if(b: Bool, a: Bool, +n: Ctx.Name(), +rest: Ctx.Names(), -out: Ctx.Names(), +k: Ctx.Name(), +j: Ctx.Name(), +eb: {Sd.Name.is_eq(n, k) == b : Bool}, +ea: {Sd.Name.is_eq(n, j) == a : Bool}, +no: {Sd.Name.is_eq(k, j) == False{} : Bool}, h: {Bool.or(a, Th.Names.has(rest, j)) == True{} : Bool},
  go: Has(rest, j) -> Has(out, j)) -> Has(Drop.if(b, n, rest, out), j):
  match b a:
    case True{} True{}:
      K.ft(Has(rest, j), Equal.trans(Bool, True{}, Sd.Name.is_eq(n, j), False{}, Equal.sym(Bool, Sd.Name.is_eq(n, j), True{}, ea), (%Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, eb)) : {Sd.Name.is_eq(_, j) == False{} : Bool}; no)))
    case True{} False{}:
      h
    case False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), True{}, ea) : {Bool.or(_, Th.Names.has(out, j)) == True{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, j), False{}, ea) : {Bool.or(_, Th.Names.has(out, j)) == True{} : Bool}
      go(h)

def drop_has(m: Ctx.Names(), +k: Ctx.Name(), +j: Ctx.Name(), +no: {Sd.Name.is_eq(k, j) == False{} : Bool}, h: Has(m, j)) -> Has(Drop(m, k), j):
  match m:
    case Nil{}:
      h
    case Con{+n, +rest}:
      has_if(Sd.Name.is_eq(n, k), Sd.Name.is_eq(n, j), n, rest, Drop(rest, k), k, j, {==}, {==}, no, h, g => drop_has(rest, k, j, no, g))

def or_none(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Sp.And<{a == False{} : Bool}, {b == False{} : Bool}>:
  match a:
    case True{}:
      K.ft(Sp.And<{True{} == False{} : Bool}, {b == False{} : Bool}>, h)
    case False{}:
      Sp.And{{==}, h}

def in_two(-more_k: Bool, +more: Ctx.Names(), +m: Ctx.Names(), +k: Ctx.Name(), +j: Ctx.Name(), no: Sp.And<{Sd.Name.is_eq(j, k) == False{} : Bool}, {more_k == False{} : Bool}>, hj: Has(m, j), go: {more_k == False{} : Bool} -> O.In(more, Drop(m, k))) ->
  {Bool.and(Th.Names.has(Drop(m, k), j), Th.Names.within(more, Drop(m, k))) == True{} : Bool}:
  match no:
    case Sp.And{a, b}:
      K.and.i(Th.Names.has(Drop(m, k), j), Th.Names.within(more, Drop(m, k)), drop_has(m, k, j, Np.name.sym(j, k, a), hj), go(b))

def drop_in(js: Ctx.Names(), +m: Ctx.Names(), +k: Ctx.Name(), no: {Th.Names.has(js, k) == False{} : Bool}, +h: O.In(js, m)) -> O.In(js, Drop(m, k)):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      in_two(Th.Names.has(more, k), more, m, k, j, or_none(Sd.Name.is_eq(j, k), Th.Names.has(more, k), no), K.and.l(Th.Names.has(m, j), Th.Names.within(more, m), h), g => drop_in(more, m, k, g, K.and.r(Th.Names.has(m, j), Th.Names.within(more, m), h)))

def not_is(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def few(ks: Ctx.Names(), +m: Ctx.Names(), +o: {Once(ks) == True{} : Bool}, +h: O.In(ks, m)) -> Le(Len(ks), Len(m)):
  match ks:
    case Nil{}:
      K.le.of_zero(Len(m))
    case Con{+k, +rest}:
      %drop_len(m, k, K.and.l(Th.Names.has(m, k), Th.Names.within(rest, m), h)) : Le(1n+Len(rest), _)
      few(rest, Drop(m, k), K.and.r(Bool.not(Th.Names.has(rest, k)), Once(rest), o),
        drop_in(rest, m, k, not_is(Th.Names.has(rest, k), K.and.l(Bool.not(Th.Names.has(rest, k)), Once(rest), o)), K.and.r(Th.Names.has(m, k), Th.Names.within(rest, m), h)))

# The names of a part are names of its defs
# -----------------------------------------

def names_len(ds: Ctx.Defs()) -> {Len(Sl.Defs.names(ds)) == List.length(&2, Bk.Def, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{d, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(Sl.Defs.names(rest)), List.length(&2, Bk.Def, rest), names_len(rest))

def keep_if(b: Bool, a: Bool, +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +kept: Ctx.Defs(), +r: Ctx.Names(), +k: Ctx.Name(), eb: {Sd.Name.is_eq(n, k) == b : Bool}, ea: {Th.Names.has(r, n) == a : Bool}, hr: Has(r, k),
  -rest: Bool, hd: {Bool.or(b, rest) == True{} : Bool}, go: {rest == True{} : Bool} -> Has(Sl.Defs.names(kept), k)) -> Has(Sl.Defs.names(D.Defs.keep.if(a, Bk.Def{n, T, v, o}, kept)), k):
  match b a:
    case True{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(kept), k)) == True{} : Bool}
      {==}
    case True{} False{}:
      K.ft(Has(Sl.Defs.names(kept), k), Equal.trans(Bool, True{}, Th.Names.has(r, n), False{}, Equal.sym(Bool, Th.Names.has(r, n), True{}, (%Equal.sym(Ctx.Name(), n, k, Np.name.eq(n, k, eb)) : Has(r, _); hr)), ea))
    case False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eb) : {Bool.or(_, Th.Names.has(Sl.Defs.names(kept), k)) == True{} : Bool}
      go(hd)
    case False{} False{}:
      go(hd)

def keep_has(ds: Ctx.Defs(), +r: Ctx.Names(), +k: Ctx.Name(), +hr: Has(r, k), hd: Has(Sl.Defs.names(ds), k)) -> Has(Sl.Defs.names(D.Defs.keep(ds, r)), k):
  match ds:
    case Nil{}:
      hd
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      keep_if(Sd.Name.is_eq(n, k), Th.Names.has(r, n), n, T, v, o, D.Defs.keep(rest, r), r, k, {==}, {==}, hr, Th.Names.has(Sl.Defs.names(rest), k), hd, g => keep_has(rest, r, k, hr, g))

def keep_in(js: Ctx.Names(), +ds: Ctx.Defs(), +r: Ctx.Names(), +hr: O.In(js, r), +hd: O.In(js, Sl.Defs.names(ds))) -> O.In(js, Sl.Defs.names(D.Defs.keep(ds, r))):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +more}:
      K.and.i(Th.Names.has(Sl.Defs.names(D.Defs.keep(ds, r)), j), Th.Names.within(more, Sl.Defs.names(D.Defs.keep(ds, r))),
        keep_has(ds, r, j, K.and.l(Th.Names.has(r, j), Th.Names.within(more, r), hr), K.and.l(Th.Names.has(Sl.Defs.names(ds), j), Th.Names.within(more, Sl.Defs.names(ds)), hd)),
        keep_in(more, ds, r, K.and.r(Th.Names.has(r, j), Th.Names.within(more, r), hr), K.and.r(Th.Names.has(Sl.Defs.names(ds), j), Th.Names.within(more, Sl.Defs.names(ds)), hd)))

def size_is(p: V.Part) -> {V.Part.size(p) == Len(Sp.Part.ks(p)) : Nat}:
  match p:
    case V.Part{_, _}:
      {==}

# the names of the part of ks are no more than the defs of the part r of the book
def part_few(+book: Ctx.Defs(), +open: Ctx.Names(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Defs.fill(book, open, w)>, +ks: Ctx.Names(), +r: Ctx.Names(), +hr: O.In(Pt.C(x, ks), r)) ->
  Le(V.Part.size(V.Names.part(ks, x)), List.length(&2, Bk.Def, D.Defs.keep(book, r))):
  +ds = D.Defs.fill(book, open, w)
  %Equal.sym(Nat, V.Part.size(V.Names.part(ks, x)), Len(Sp.Part.ks(V.Names.part(ks, x))), size_is(V.Names.part(ks, x))) : Le(_, List.length(&2, Bk.Def, D.Defs.keep(book, r)))
  %names_len(D.Defs.keep(book, r)) : Le(Len(Sp.Part.ks(V.Names.part(ks, x))), _)
  few(Pt.C(x, ks), Sl.Defs.names(D.Defs.keep(book, r)), part_once(x, ds, sf, ks), keep_in(Pt.C(x, ks), book, r, hr, (%H.fill_names(book, open, w) : O.In(Pt.C(x, ks), _); Pt.known(x, ds, sf, ks))))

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
