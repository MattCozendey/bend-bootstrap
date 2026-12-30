import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../edit.bend as E
import ./solver_hints.bend as H
import ./solver_names.bend as N
import ./edit_left.bend as Lf
import ./edit_users.bend as Eu
import ./edit_shelf.bend as Es
import ./ones_edit.bend as Oe
import ./solver_told.bend as To
import ./term_refs.bend as Tr
import ./ctx.bend as Ctx

# The hints for the misnamed after an edit
# ========================================
#
# An edit looks only at the defs whose hint can change (E.Hints.change). This gives what a new look at the whole book
# gives (V.Hints.bad).

def Bad() -> Data:
  Maybe<&2, V.Misnamed>

def Hints() -> Data:
  List<&2, Sl.Hint>

# the book after the change
def Next(i: D.Instance, c: Sl.Change) -> Ctx.Defs():
  Sl.Instance.book(Sl.Instance.change(i, c))

# the names before the change, and after it
def A(i: D.Instance) -> Ctx.Marks():
  H.Known(Sl.Instance.book(i))

def B(i: D.Instance, c: Sl.Change) -> Ctx.Marks():
  H.Known(Next(i, c))

def At(+k: Ctx.Name(), s: Ctx.Marks()) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, k, s)

# The names but the changed one stay
# ----------------------------------

def Count(ds: Ctx.Defs(), +k: Ctx.Name()) -> Nat:
  Sl.Defs.count(ds, k)

def if_cong(b: Bool, -x: Nat, -y: Nat, e: {x == y : Nat}) -> {Sl.Defs.count.if(b, x) == Sl.Defs.count.if(b, y) : Nat}:
  Equal.cong(Nat, Nat, n => Sl.Defs.count.if(b, n), x, y, e)

# d has another name than k
def past(+d: Bk.Def, -r: Ctx.Defs(), +k: Ctx.Name(), h: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Con{d, r}, k) == Count(r, k) : Nat}:
  match d:
    case Bk.Def{n, _, _, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, h) : {Sl.Defs.count.if(_, Count(r, k)) == Count(r, k) : Nat}
      {==}

def is_other(+a: Ctx.Name(), +n: Ctx.Name(), +k: Ctx.Name(), e: Ctx.Is(Sd.Name.is_eq(a, n)), h: Ctx.No(Sd.Name.is_eq(n, k))) -> Ctx.No(Sd.Name.is_eq(a, k)):
  %Equal.sym(Ctx.Name(), a, n, Np.name.eq(a, n, e)) : Ctx.No(Sd.Name.is_eq(_, k))
  h

def swap_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +r: Ctx.Defs(), +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k)), eb: {Sd.Name.is_eq(L.Def.name(old), L.Def.name(d)) == b : Bool}, ih: {Count(Sl.Defs.swap(r, d), k) == Count(r, k) : Nat}) ->
  {Count(Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(r, d), r), k) == Count(Con{old, r}, k) : Nat}:
  match b d old:
    case True{} Bk.Def{+n, +T, +v, +o} Bk.Def{+m, +T2, +v2, +o2}:
      Equal.trans(Nat, Count(Con{Bk.Def{n, T, v, o}, r}, k), Count(r, k), Count(Con{Bk.Def{m, T2, v2, o2}, r}, k), past(Bk.Def{n, T, v, o}, r, k, ne),
        Equal.sym(Nat, Count(Con{Bk.Def{m, T2, v2, o2}, r}, k), Count(r, k), past(Bk.Def{m, T2, v2, o2}, r, k, is_other(m, n, k, eb, ne))))
    case False{} +d Bk.Def{+m, +T2, +v2, +o2}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.swap(r, d), k), Count(r, k), ih)

def count_swap(ds: Ctx.Defs(), +d: Bk.Def, +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.swap(ds, d), k) == Count(ds, k) : Nat}:
  match ds d:
    case Nil{} +d:
      past(d, Nil{}, k, ne)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +r} Bk.Def{+n, +T, +v, +o}:
      swap_step(Sd.Name.is_eq(m, n), Bk.Def{n, T, v, o}, Bk.Def{m, T2, v2, o2}, r, k, ne, {==}, count_swap(r, Bk.Def{n, T, v, o}, k, ne))

def count_add(ds: Ctx.Defs(), +d: Bk.Def, +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.add(ds, d), k) == Count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      past(d, Nil{}, k, ne)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +r}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.add(r, d), k), Count(r, k), count_add(r, d, k, ne))

def count_put(b: Bool, +ds: Ctx.Defs(), +d: Bk.Def, +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.put.at(b, ds, d), k) == Count(ds, k) : Nat}:
  match b:
    case True{}:
      count_add(ds, d, k, ne)
    case False{}:
      count_swap(ds, d, k, ne)

def before_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +r: Ctx.Defs(), +at: Ctx.Name(), +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k)), ih: {Count(Sl.Defs.before(r, d, at), k) == Count(r, k) : Nat}) ->
  {Count(Sl.Defs.before.if(b, d, old, u => Sl.Defs.before(r, d, at), r), k) == Count(Con{old, r}, k) : Nat}:
  match b old:
    case True{} +old:
      past(d, Con{old, r}, k, ne)
    case False{} Bk.Def{+m, +T2, +v2, +o2}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.before(r, d, at), k), Count(r, k), ih)

def count_before(ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.before(ds, d, at), k) == Count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      past(d, Nil{}, k, ne)
    case Con{+old, +r}:
      before_step(Sd.Name.is_eq(L.Def.name(old), at), d, old, r, at, k, ne, count_before(r, d, at, k, ne))

def count_insert(there: Nat, +ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.insert(there, ds, d, at), k) == Count(ds, k) : Nat}:
  match there d:
    case 0n +d:
      count_before(ds, d, at, k, ne)
    case 1n+_ Bk.Def{+n, +T, +v, +o}:
      count_put(Nat.is_gt(Count(ds, n), 1n), ds, Bk.Def{n, T, v, o}, k, ne)

def is_first(a: Bool, h: Ctx.Is(Bool.or(a, False{}))) -> Ctx.Is(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def drop_step(b: Bool, +d: Bk.Def, +r: Ctx.Defs(), +n: Ctx.Name(), +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(n, k)), eb: {Bool.or(Sd.Name.is_eq(n, L.Def.name(d)), False{}) == b : Bool}, ih: {Count(Sl.Defs.drop(r, [n]), k) == Count(r, k) : Nat}) ->
  {Count(Sl.Defs.drop.if(b, d, Sl.Defs.drop(r, [n])), k) == Count(Con{d, r}, k) : Nat}:
  match b d:
    case True{} +d:
      Equal.trans(Nat, Count(Sl.Defs.drop(r, [n]), k), Count(r, k), Count(Con{d, r}, k), ih, Equal.sym(Nat, Count(Con{d, r}, k), Count(r, k), past(d, r, k,
        (%Np.name.eq(n, L.Def.name(d), is_first(Sd.Name.is_eq(n, L.Def.name(d)), eb)) : Ctx.No(Sd.Name.is_eq(_, k)); ne))))
    case False{} Bk.Def{+m, +T2, +v2, +o2}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.drop(r, [n]), k), Count(r, k), ih)

def count_drop(ds: Ctx.Defs(), +n: Ctx.Name(), +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(n, k))) -> {Count(Sl.Defs.drop(ds, [n]), k) == Count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+m, +T, +v, +o}, +r}:
      drop_step(Th.Names.has([n], m), Bk.Def{m, T, v, o}, r, n, k, ne, {==}, count_drop(r, n, k, ne))

def count_same(i: D.Instance, c: Sl.Change, +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(Sl.Change.name(c), k))) -> {Count(Next(i, c), k) == Count(Sl.Instance.book(i), k) : Nat}:
  match i c:
    case D.Instance{+ds, _} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, _}:
      count_put(Nat.is_gt(Count(ds, n), 1n), ds, Bk.Def{n, T, v, o}, k, ne)
    case D.Instance{+ds, _} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, _}:
      count_insert(Count(ds, n), ds, Bk.Def{n, T, v, o}, at, k, ne)
    case D.Instance{+ds, _} Sl.Change.drop{+n}:
      count_drop(ds, n, k, ne)

def alike(+i: D.Instance, +c: Sl.Change, +k: Ctx.Name(), +ne: Ctx.No(Sd.Name.is_eq(Sl.Change.name(c), k))) -> {At(k, A(i)) == At(k, B(i, c)) : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Bool>, At(k, A(i)), H.Counted(Count(Sl.Instance.book(i), k)), H.counted(Sl.Instance.book(i), k)) : {_ == At(k, B(i, c)) : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Bool>, At(k, B(i, c)), H.Counted(Count(Next(i, c), k)), H.counted(Next(i, c), k)) : {H.Counted(Count(Sl.Instance.book(i), k)) == _ : Maybe<&2, Bool>}
  %count_same(i, c, k, ne) : {H.Counted(_) == H.Counted(Count(Next(i, c), k)) : Maybe<&2, Bool>}
  {==}

# The misnamed one of a term
# --------------------------

# a new def n, or one in the place of another: the first misnamed one of a term stays, but for the name n
type Keep<-n: Ctx.Name(), -x: Bad(), -y: Bad()> is Data:
  Keep.gone{m: V.Misnamed, ex: {x == Some{m} : Bad()}, e: Ctx.Is(Sd.Name.is_eq(N.Misnamed.k(m), n))}
  Keep.same{e: {x == y : Bad()}}

# the book had no def of the name, or has it as before
type Own<-x: Maybe<&2, Bool>, -y: Maybe<&2, Bool>> is Data:
  Own.new{e: {x == None{} : Maybe<&2, Bool>}}
  Own.same{e: {x == y : Maybe<&2, Bool>}}

def look_same(m: Maybe<&2, Bool>, -m2: Maybe<&2, Bool>, e: {m == m2 : Maybe<&2, Bool>}, -n: Ctx.Name(), -k: Ctx.Name(), -r: Bad(), -r2: Bad(), h: Keep<n, r, r2>) -> Keep<n, V.Name.bad(m, k, r), V.Name.bad(m2, k, r2)>:
  match m:
    case Some{False{}}:
      %e : Keep<n, r, V.Name.bad(_, k, r2)>
      h
    case Some{True{}}:
      %e : Keep<n, Some{V.Misnamed{True{}, k}}, V.Name.bad(_, k, r2)>
      Keep.same{{==}}
    case None{}:
      %e : Keep<n, Some{V.Misnamed{False{}, k}}, V.Name.bad(_, k, r2)>
      Keep.same{{==}}

def name_own(+k: Ctx.Name(), +n: Ctx.Name(), +a: Ctx.Marks(), +b: Ctx.Marks(), -r: Bad(), -r2: Bad(), ek: Ctx.Is(Sd.Name.is_eq(k, n)), hn: Own<At(k, a), At(k, b)>, h: Keep<n, r, r2>) -> Keep<n, V.Name.bad(At(k, a), k, r), V.Name.bad(At(k, b), k, r2)>:
  match hn:
    case Own.new{e}:
      Keep.gone{V.Misnamed{False{}, k}, (%Equal.sym(Maybe<&2, Bool>, At(k, a), None{}, e) : {V.Name.bad(_, k, r) == Some{V.Misnamed{False{}, k}} : Bad()}; {==}), ek}
    case Own.same{e}:
      look_same(At(k, a), At(k, b), e, n, k, r, r2, h)

def Owns(i: D.Instance, +c: Sl.Change) -> Data:
  Own<At(Sl.Change.name(c), A(i)), At(Sl.Change.name(c), B(i, c))>

def name_keep(b: Bool, +k: Ctx.Name(), +i: D.Instance, +c: Sl.Change, -r: Bad(), -r2: Bad(), +eb: {Sd.Name.is_eq(k, Sl.Change.name(c)) == b : Bool}, hn: Owns(i, c), h: Keep<Sl.Change.name(c), r, r2>) ->
  Keep<Sl.Change.name(c), V.Name.bad(At(k, A(i)), k, r), V.Name.bad(At(k, B(i, c)), k, r2)>:
  match b:
    case True{}:
      +n = Sl.Change.name(c)
      name_own(k, n, A(i), B(i, c), r, r2, eb, (%Equal.sym(Ctx.Name(), k, n, Np.name.eq(k, n, eb)) : Own<At(_, A(i)), At(_, B(i, c))>; hn), h)
    case False{}:
      look_same(At(k, A(i)), At(k, B(i, c)), alike(i, c, k, Np.name.sym(k, Sl.Change.name(c), eb)), Sl.Change.name(c), k, r, r2, h)

def bad_fn(+ns: Nm.Trie<Bool>, +k: Ctx.Name(), +r: Bad()) -> Bad():
  V.Name.bad(Nm.Trie.get(Bool, k, ns), k, r)

def term_keep_go(x: Tr.RTree, +i: D.Instance, +c: Sl.Change, -r: Bad(), -r2: Bad(), +hn: Owns(i, c), h: Keep<Sl.Change.name(c), r, r2>) ->
  Keep<Sl.Change.name(c), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x, r), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x, r2)>:
  match x:
    case Tr.RTree.nil{}:
      h
    case Tr.RTree.ref{+k}:
      name_keep(Sd.Name.is_eq(k, Sl.Change.name(c)), k, i, c, r, r2, {==}, hn, h)
    case Tr.RTree.two{+x1, +x2}:
      term_keep_go(x1, i, c, Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x2, r), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x2, r2), hn, term_keep_go(x2, i, c, r, r2, hn, h))
    case Tr.RTree.tri{+x1, +x2, +x3}:
      -a3 = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x3, r)
      -b3 = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x3, r2)
      term_keep_go(x1, i, c, Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x2, a3), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x2, b3), hn,
        term_keep_go(x2, i, c, a3, b3, hn, term_keep_go(x3, i, c, r, r2, hn, h)))

def term_keep(t: Bk.Term, +i: D.Instance, +c: Sl.Change, -r: Bad(), -r2: Bad(), +hn: Owns(i, c), h: Keep<Sl.Change.name(c), r, r2>) -> Keep<Sl.Change.name(c), V.Term.bad(t, A(i), r), V.Term.bad(t, B(i, c), r2)>:
  Tr.with_term(t, u => Keep<Sl.Change.name(c), r, r2> -> Keep<Sl.Change.name(c), V.Term.bad(u, A(i), r), V.Term.bad(u, B(i, c), r2)>, +u => h0 =>
    (%Equal.sym(Bad(), V.Term.bad(u, A(i), r), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), Tr.rtree(u), r), Tr.bad_eq(A(i), u, r)) : Keep<Sl.Change.name(c), _, V.Term.bad(u, B(i, c), r2)>
      %Equal.sym(Bad(), V.Term.bad(u, B(i, c), r2), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), Tr.rtree(u), r2), Tr.bad_eq(B(i, c), u, r2)) : Keep<Sl.Change.name(c), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), Tr.rtree(u), r), _>
      term_keep_go(Tr.rtree(u), i, c, r, r2, hn, h0)))(h)

# A term that names nothing that goes
# -----------------------------------

def not_gone(b: Bool, +k: Ctx.Name(), +n: Ctx.Name(), -g: Ctx.Marks(), hg: Lf.In(g, n), h: Ctx.No(Y.Marks.has(k, g)), eb: {Sd.Name.is_eq(n, k) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Y.Marks.has(k, g), True{}, Equal.sym(Bool, Y.Marks.has(k, g), False{}, h), (%Np.name.eq(n, k, eb) : Lf.In(g, _); hg)))
    case False{}:
      {==}

def term_same_go(x: Tr.RTree, +i: D.Instance, +c: Sl.Change, +g: Ctx.Marks(), -r: Bad(), -r2: Bad(), +hg: Lf.In(g, Sl.Change.name(c)),
  +h: Ctx.No(Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), g, x)), e: {r == r2 : Bad()}) ->
  {Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x, r) == Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x, r2) : Bad()}:
  match x:
    case Tr.RTree.nil{}:
      e
    case Tr.RTree.ref{+k}:
      +n = Sl.Change.name(c)
      %e : {V.Name.bad(At(k, A(i)), k, r) == V.Name.bad(At(k, B(i, c)), k, _) : Bad()}
      %alike(i, c, k, not_gone(Sd.Name.is_eq(n, k), k, n, g, hg, h, {==})) : {V.Name.bad(At(k, A(i)), k, r) == V.Name.bad(_, k, r) : Bad()}
      {==}
    case Tr.RTree.two{+x1, +x2}:
      +h1 = Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), g, x1)
      +h2 = Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), g, x2)
      term_same_go(x1, i, c, g, Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x2, r), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x2, r2), hg, H.or_no_l(h1, h2, h),
        term_same_go(x2, i, c, g, r, r2, hg, H.or_no_r(h1, h2, h), e))
    case Tr.RTree.tri{+x1, +x2, +x3}:
      +h1 = Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), g, x1)
      +h2 = Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), g, x2)
      +h3 = Tr.ror(~Ctx.Marks(), ~(g0 => k => Y.Marks.has(k, g0)), g, x3)
      +hr = H.or_no_r(h1, Bool.or(h2, h3), h)
      -a3 = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x3, r)
      -b3 = Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x3, r2)
      term_same_go(x1, i, c, g, Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), x2, a3), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), x2, b3), hg, H.or_no_l(h1, Bool.or(h2, h3), h),
        term_same_go(x2, i, c, g, a3, b3, hg, H.or_no_l(h2, h3, hr), term_same_go(x3, i, c, g, r, r2, hg, H.or_no_r(h2, h3, hr), e)))

def term_same(t: Bk.Term, +i: D.Instance, +c: Sl.Change, +g: Ctx.Marks(), -r: Bad(), -r2: Bad(), +hg: Lf.In(g, Sl.Change.name(c)), +h: Ctx.No(E.Term.hits(t, g)), e: {r == r2 : Bad()}) -> {V.Term.bad(t, A(i), r) == V.Term.bad(t, B(i, c), r2) : Bad()}:
  Tr.with_term(t, u => @+h0: Ctx.No(E.Term.hits(u, g)) -> {r == r2 : Bad()} -> {V.Term.bad(u, A(i), r) == V.Term.bad(u, B(i, c), r2) : Bad()}, +u => +h0 => e0 =>
    (%Equal.sym(Bad(), V.Term.bad(u, A(i), r), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), Tr.rtree(u), r), Tr.bad_eq(A(i), u, r)) : {_ == V.Term.bad(u, B(i, c), r2) : Bad()}
      %Equal.sym(Bad(), V.Term.bad(u, B(i, c), r2), Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, B(i, c), Tr.rtree(u), r2), Tr.bad_eq(B(i, c), u, r2)) : {Tr.rfold(~Nm.Trie<Bool>, ~Bad(), ~bad_fn, A(i), Tr.rtree(u), r) == _ : Bad()}
      term_same_go(Tr.rtree(u), i, c, g, r, r2, hg, (%Tr.hits_eq(g, u) : {_ == False{} : Bool}; h0), e0)))(h, e)

# What the hints before the change say of a def
# ---------------------------------------------

def Know(k: Ctx.Name(), t: Nm.Trie<E.Known>) -> Maybe<&2, E.Known>:
  Nm.Trie.get(E.Known, k, t)

def Hint.k(h: Sl.Hint) -> Ctx.Name():
  match h:
    case Sl.Hint.missing{_, k}:
      k
    case Sl.Hint.twice{_, k}:
      k
    case _:
      Nil{}

# m: what is known of a def with the hint h
def Good(m: Maybe<&2, E.Known>, h: Maybe<&2, Sl.Hint>, n: Ctx.Name()) -> Data:
  match m:
    case None{}:
      {h == None{} : Maybe<&2, Sl.Hint>}
    case Some{E.Known.look{}}:
      Unit
    case Some{E.Known.stays{+h0}}:
      Sp.And<{h == Some{h0} : Maybe<&2, Sl.Hint>}, Ctx.No(Sd.Name.is_eq(Hint.k(h0), n))>

def Of(+j: Ctx.Name(), +n: Ctx.Name(), +k: Ctx.Name(), +s: Ctx.Marks(), h: Sl.Hint) -> E.Known:
  E.Known.if(Bool.not(Bool.or(Sd.Name.is_eq(j, n), E.Mark.is_twice(At(k, s)))), h)

def look_twice(x: Bool, -t: Bool, -h0: Sl.Hint, -h: Maybe<&2, Sl.Hint>, -n: Ctx.Name(), e: Ctx.Is(t)) -> Good(Some{E.Known.if(Bool.not(Bool.or(x, t)), h0)}, h, n):
  %Equal.sym(Bool, t, True{}, e) : Good(Some{E.Known.if(Bool.not(Bool.or(x, _)), h0)}, h, n)
  %Equal.sym(Bool, Bool.or(x, True{}), True{}, K.or.t(x)) : Good(Some{E.Known.if(Bool.not(_), h0)}, h, n)
  Unit{}

# the hint of the def k0 is put. When the names are the same, the book has two defs of the name
def put_step(b: Bool, +k0: Ctx.Name(), +k: Ctx.Name(), +j: Ctx.Name(), +h0: Sl.Hint, +t: Nm.Trie<E.Known>, +n: Ctx.Name(), +s: Ctx.Marks(), -h: Maybe<&2, Sl.Hint>, +eb: {Sd.Name.is_eq(k, k0) == b : Bool}, tw: Ctx.Is(Bool.or(Bool.not(b), E.Mark.is_twice(At(k, s)))), g: Good(Know(k, t), h, n)) ->
  Good(Know(k, Nm.Trie.set(E.Known, k0, Some{Of(j, n, k0, s, h0)}, t)), h, n):
  match b:
    case False{}:
      %Equal.sym(Maybe<&2, E.Known>, Know(k, Nm.Trie.set(E.Known, k0, Some{Of(j, n, k0, s, h0)}, t)), Know(k, t), Np.get.other(E.Known, k, k0, Some{Of(j, n, k0, s, h0)}, t, eb)) : Good(_, h, n)
      g
    case True{}:
      %Np.name.eq(k, k0, eb) : Good(Know(k, Nm.Trie.set(E.Known, _, Some{Of(j, n, _, s, h0)}, t)), h, n)
      %Equal.sym(Maybe<&2, E.Known>, Know(k, Nm.Trie.set(E.Known, k, Some{Of(j, n, k, s, h0)}, t)), Some{Of(j, n, k, s, h0)}, Np.get.same(E.Known, k, Some{Of(j, n, k, s, h0)}, t)) : Good(_, h, n)
      look_twice(Sd.Name.is_eq(j, n), E.Mark.is_twice(At(k, s)), h0, h, n, tw)

def bad_step(m: Bad(), +b: Bool, +k0: Ctx.Name(), +k: Ctx.Name(), +hs: Hints(), +n: Ctx.Name(), +s: Ctx.Marks(), -h: Maybe<&2, Sl.Hint>, eb: {Sd.Name.is_eq(k, k0) == b : Bool}, tw: Ctx.Is(Bool.or(Bool.not(b), E.Mark.is_twice(At(k, s)))), g: Good(Know(k, E.Hints.known(hs, n, s)), h, n)) ->
  Good(Know(k, E.Hints.known(V.Hint.cons(V.Hint.bad(m, k0), hs), n, s)), h, n):
  match m:
    case None{}:
      g
    case Some{V.Misnamed{True{}, +j}}:
      put_step(b, k0, k, j, Sl.Hint.twice{Some{k0}, j}, E.Hints.known(hs, n, s), n, s, h, eb, tw, g)
    case Some{V.Misnamed{False{}, +j}}:
      put_step(b, k0, k, j, Sl.Hint.missing{Some{k0}, j}, E.Hints.known(hs, n, s), n, s, h, eb, tw, g)

def own_if(z: Bool, +a: Bool, +t: Bool, +h0: Sl.Hint, +n: Ctx.Name(), ez: {Bool.or(a, t) == z : Bool}, ea: {Sd.Name.is_eq(Hint.k(h0), n) == a : Bool}) -> Good(Some{E.Known.if(Bool.not(z), h0)}, Some{h0}, n):
  match z:
    case True{}:
      Unit{}
    case False{}:
      Sp.And{{==}, Equal.trans(Bool, Sd.Name.is_eq(Hint.k(h0), n), a, False{}, ea, H.or_no_l(a, t, ez))}

def own_put(+k: Ctx.Name(), +h0: Sl.Hint, +t: Nm.Trie<E.Known>, +n: Ctx.Name(), +s: Ctx.Marks()) -> Good(Know(k, Nm.Trie.set(E.Known, k, Some{Of(Hint.k(h0), n, k, s, h0)}, t)), Some{h0}, n):
  %Equal.sym(Maybe<&2, E.Known>, Know(k, Nm.Trie.set(E.Known, k, Some{Of(Hint.k(h0), n, k, s, h0)}, t)), Some{Of(Hint.k(h0), n, k, s, h0)}, Np.get.same(E.Known, k, Some{Of(Hint.k(h0), n, k, s, h0)}, t)) : Good(_, Some{h0}, n)
  +a = Sd.Name.is_eq(Hint.k(h0), n)
  +tw = E.Mark.is_twice(At(k, s))
  own_if(Bool.or(a, tw), a, tw, h0, n, {==}, {==})

# the hint of the def itself, before the ones that say nothing of its name
def own_step(m: Bad(), +k: Ctx.Name(), +hs: Hints(), +n: Ctx.Name(), +s: Ctx.Marks(), q: Good(Know(k, E.Hints.known(hs, n, s)), None{}, n)) -> Good(Know(k, E.Hints.known(V.Hint.cons(V.Hint.bad(m, k), hs), n, s)), V.Hint.bad(m, k), n):
  match m:
    case None{}:
      q
    case Some{V.Misnamed{True{}, +j}}:
      own_put(k, Sl.Hint.twice{Some{k}, j}, E.Hints.known(hs, n, s), n, s)
    case Some{V.Misnamed{False{}, +j}}:
      own_put(k, Sl.Hint.missing{Some{k}, j}, E.Hints.known(hs, n, s), n, s)

# no def of the name k, or the book has two of it
def Alone(ds: Ctx.Defs(), +k: Ctx.Name(), +s: Ctx.Marks()) -> Data:
  Sp.Every(Bk.Def, ds, d => Ctx.Is(Bool.or(Bool.not(Sd.Name.is_eq(k, L.Def.name(d))), E.Mark.is_twice(At(k, s)))))

def Bads(ds: Ctx.Defs(), +a: Ctx.Marks()) -> Hints():
  V.Hints.bad(ds, a)

def Mis(T: Bk.Term, v: Bk.Term, +a: Ctx.Marks()) -> Bad():
  V.Term.bad(T, a, V.Term.bad(v, a, None{}))

def quiet(ds: Ctx.Defs(), +k: Ctx.Name(), +a: Ctx.Marks(), +n: Ctx.Name(), +s: Ctx.Marks(), al: Alone(ds, k, s)) -> Good(Know(k, E.Hints.known(Bads(ds, a), n, s)), None{}, n):
  match ds al:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+m, +T, +v, _}, +r} Sp.And{x, xs}:
      bad_step(Mis(T, v, a), Sd.Name.is_eq(k, m), m, k, Bads(r, a), n, s, None{}, {==}, x, quiet(r, k, a, n, s, xs))

def back(ds: Ctx.Defs(), +xs: Ctx.Defs(), +k: Ctx.Name(), +a: Ctx.Marks(), +n: Ctx.Name(), +s: Ctx.Marks(), +h: Maybe<&2, Sl.Hint>, al: Alone(ds, k, s), g: Good(Know(k, E.Hints.known(Bads(xs, a), n, s)), h, n)) -> Good(Know(k, E.Hints.known(Bads(Eu.Back(ds, xs), a), n, s)), h, n):
  match ds al:
    case Nil{} _:
      g
    case Con{Bk.Def{+m, +T, +v, +o}, +r} Sp.And{x, more}:
      back(r, Con{Bk.Def{m, T, v, o}, xs}, k, a, n, s, h, more, bad_step(Mis(T, v, a), Sd.Name.is_eq(k, m), m, k, Bads(xs, a), n, s, h, {==}, x, g))

# Which defs have the name
# ------------------------

def alone_yes(ds: Ctx.Defs(), +k: Ctx.Name(), +s: Ctx.Marks(), +h: Ctx.Is(E.Mark.is_twice(At(k, s)))) -> Alone(ds, k, s):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +r}:
      Sp.And{(%Equal.sym(Bool, E.Mark.is_twice(At(k, s)), True{}, h) : Ctx.Is(Bool.or(Bool.not(Sd.Name.is_eq(k, L.Def.name(d))), _)); K.or.t(Bool.not(Sd.Name.is_eq(k, L.Def.name(d))))), alone_yes(r, k, s, h)}

def other_name(+m: Ctx.Name(), +k: Ctx.Name(), -t: Bool, h: Ctx.No(Sd.Name.is_eq(m, k))) -> Ctx.Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), t)):
  %Equal.sym(Bool, Sd.Name.is_eq(k, m), False{}, Np.name.sym(m, k, h)) : Ctx.Is(Bool.or(Bool.not(_), t))
  {==}

def zero_if(b: Bool, -c: Nat, h: {Sl.Defs.count.if(b, c) == 0n : Nat}) -> Sp.And<Ctx.No(b), {c == 0n : Nat}>:
  match b:
    case True{}:
      K.ft(Sp.And<Ctx.No(True{}), {c == 0n : Nat}>, Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), 1n+c, 0n, h))
    case False{}:
      Sp.And{{==}, h}

def alone_step(+m: Ctx.Name(), +k: Ctx.Name(), +s: Ctx.Marks(), -r: Ctx.Defs(), x: Sp.And<Ctx.No(Sd.Name.is_eq(m, k)), {Count(r, k) == 0n : Nat}>, go: {Count(r, k) == 0n : Nat} -> Alone(r, k, s)) ->
  Sp.And<Ctx.Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), E.Mark.is_twice(At(k, s)))), Alone(r, k, s)>:
  match x:
    case Sp.And{a, b}:
      Sp.And{other_name(m, k, E.Mark.is_twice(At(k, s)), a), go(b)}

def alone_none(ds: Ctx.Defs(), +k: Ctx.Name(), +s: Ctx.Marks(), h: {Count(ds, k) == 0n : Nat}) -> Alone(ds, k, s):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+m, _, _, _}, +r}:
      alone_step(m, k, s, r, zero_if(Sd.Name.is_eq(m, k), Count(r, k), h), x => alone_none(r, k, s, x))

def gt_if(b: Bool, c: Nat, h: Ctx.Is(Nat.is_gt(c, 1n))) -> Ctx.Is(Nat.is_gt(Sl.Defs.count.if(b, c), 1n)):
  match b c:
    case True{} 0n:
      K.ff(Ctx.Is(Nat.is_gt(1n, 1n)), h)
    case True{} 1n+_:
      {==}
    case False{} c:
      h

def back_gt(ds: Ctx.Defs(), +xs: Ctx.Defs(), +k: Ctx.Name(), h: Ctx.Is(Nat.is_gt(Count(xs, k), 1n))) -> Ctx.Is(Nat.is_gt(Count(Eu.Back(ds, xs), k), 1n)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+m, +T, +v, +o}, +r}:
      back_gt(r, Con{Bk.Def{m, T, v, o}, xs}, k, gt_if(Sd.Name.is_eq(m, k), Count(xs, k), h))

def back_step(b: Bool, +m: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +xs: Ctx.Defs(), +k: Ctx.Name(), +s: Ctx.Marks(), +c: Nat, +eb: {Sd.Name.is_eq(m, k) == b : Bool}, +h1: {Count(xs, k) == 1n+c : Nat}, h: Ctx.No(Nat.is_gt(Count(Eu.Back(r, Con{Bk.Def{m, T, v, o}, xs}), k), 1n)),
  go: {Count(Con{Bk.Def{m, T, v, o}, xs}, k) == 1n+c : Nat} -> Alone(r, k, s)) -> Sp.And<Ctx.Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), E.Mark.is_twice(At(k, s)))), Alone(r, k, s)>:
  match b:
    case True{}:
      H.true_not(Sp.And<Ctx.Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), E.Mark.is_twice(At(k, s)))), Alone(r, k, s)>, Nat.is_gt(Count(Eu.Back(r, Con{Bk.Def{m, T, v, o}, xs}), k), 1n),
        back_gt(r, Con{Bk.Def{m, T, v, o}, xs}, k,
          (%Equal.sym(Bool, Sd.Name.is_eq(m, k), True{}, eb) : Ctx.Is(Nat.is_gt(Sl.Defs.count.if(_, Count(xs, k)), 1n))
            %Equal.sym(Nat, Count(xs, k), 1n+c, h1) : Ctx.Is(Nat.is_gt(1n+_, 1n))
            {==})), h)
    case False{}:
      Sp.And{other_name(m, k, E.Mark.is_twice(At(k, s)), eb), go((%Equal.sym(Bool, Sd.Name.is_eq(m, k), False{}, eb) : {Sl.Defs.count.if(_, Count(xs, k)) == 1n+c : Nat}; h1))}

def alone_back(ds: Ctx.Defs(), +xs: Ctx.Defs(), +k: Ctx.Name(), +s: Ctx.Marks(), +c: Nat, +h1: {Count(xs, k) == 1n+c : Nat}, +h: Ctx.No(Nat.is_gt(Count(Eu.Back(ds, xs), k), 1n))) -> Alone(ds, k, s):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+m, +T, +v, +o}, +r}:
      back_step(Sd.Name.is_eq(m, k), m, T, v, o, r, xs, k, s, c, {==}, h1, h, x => alone_back(r, Con{Bk.Def{m, T, v, o}, xs}, k, s, c, x, h))

def next_of(+k: Ctx.Name(), -r: Ctx.Defs(), +m: Ctx.Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, e: Ctx.Is(Sd.Name.is_eq(m, k))) -> {Count(Con{Bk.Def{m, T, v, o}, r}, k) == 1n+Count(r, k) : Nat}:
  %Equal.sym(Bool, Sd.Name.is_eq(m, k), True{}, e) : {Sl.Defs.count.if(_, Count(r, k)) == 1n+Count(r, k) : Nat}
  {==}

def none_more(c: Nat, h: Ctx.No(Nat.is_gt(1n+c, 1n))) -> {c == 0n : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      K.ft({1n+p == 0n : Nat}, h)

def twice_or(c: Nat) -> Ctx.Is(Bool.or(E.Mark.is_twice(H.Counted(c)), Bool.not(Nat.is_gt(c, 1n)))):
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

def not_true(b: Bool, h: Ctx.Is(Bool.not(b))) -> Ctx.No(b):
  match b:
    case True{}:
      K.ff(Ctx.No(True{}), h)
    case False{}:
      {==}

# a def that stands after others counts with the ones after it
def one_of(b: Bool, +a: Ctx.Defs(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), eb: {Nat.is_gt(1n+Count(r, k), 1n) == b : Bool}, e1: {Count(Con{Bk.Def{k, T, v, o}, r}, k) == 1n+Count(r, k) : Nat}, h: Ctx.No(Nat.is_gt(Count(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), k), 1n))) -> Ctx.No(b):
  match b:
    case True{}:
      H.true_not(Ctx.No(True{}), Nat.is_gt(Count(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), k), 1n), back_gt(a, Con{Bk.Def{k, T, v, o}, r}, k, (%Equal.sym(Nat, Count(Con{Bk.Def{k, T, v, o}, r}, k), 1n+Count(r, k), e1) : Ctx.Is(Nat.is_gt(_, 1n)); eb)), h)
    case False{}:
      {==}

# the def k stands after the defs a, the last one of them first
def place(t: Bool, +a: Ctx.Defs(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +as: Ctx.Marks(), +n: Ctx.Name(), +s: Ctx.Marks(), +et: {E.Mark.is_twice(At(k, s)) == t : Bool}, hb: Ctx.Is(Bool.or(t, Bool.not(Nat.is_gt(Count(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), k), 1n))))) ->
  Good(Know(k, E.Hints.known(Bads(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), as), n, s)), V.Hint.bad(Mis(T, v, as), k), n):
  match t:
    case True{}:
      back(a, Con{Bk.Def{k, T, v, o}, r}, k, as, n, s, V.Hint.bad(Mis(T, v, as), k), alone_yes(a, k, s, et), own_step(Mis(T, v, as), k, Bads(r, as), n, s, quiet(r, k, as, n, s, alone_yes(r, k, s, et))))
    case False{}:
      +all = Eu.Back(a, Con{Bk.Def{k, T, v, o}, r})
      +h = not_true(Nat.is_gt(Count(all, k), 1n), hb)
      +e1 = next_of(k, r, k, T, v, o, Np.name.refl(k))
      +z = none_more(Count(r, k), one_of(Nat.is_gt(1n+Count(r, k), 1n), a, k, T, v, o, r, {==}, e1, h))
      back(a, Con{Bk.Def{k, T, v, o}, r}, k, as, n, s, V.Hint.bad(Mis(T, v, as), k), alone_back(a, Con{Bk.Def{k, T, v, o}, r}, k, s, Count(r, k), e1, h), own_step(Mis(T, v, as), k, Bads(r, as), n, s, quiet(r, k, as, n, s, alone_none(r, k, s, z))))

# What the edit finds for a def
# -----------------------------

def some_or(m: Maybe<&2, Sl.Hint>) -> Sl.Hint:
  match m:
    case Some{h}:
      h
    case None{}:
      Sl.Hint.cut{Nil{}}

def some_bad(+m: V.Misnamed, +k: Ctx.Name(), -h0: Sl.Hint, e: {V.Hint.bad(Some{m}, k) == Some{h0} : Maybe<&2, Sl.Hint>}) -> {N.Misnamed.k(m) == Hint.k(h0) : Ctx.Name()}:
  match m:
    case V.Misnamed{True{}, +j}:
      Equal.cong(Maybe<&2, Sl.Hint>, Ctx.Name(), x => Hint.k(some_or(x)), Some{Sl.Hint.twice{Some{k}, j}}, Some{h0}, e)
    case V.Misnamed{False{}, +j}:
      Equal.cong(Maybe<&2, Sl.Hint>, Ctx.Name(), x => Hint.k(some_or(x)), Some{Sl.Hint.missing{Some{k}, j}}, Some{h0}, e)

def none_bad(m: V.Misnamed, -k: Ctx.Name(), e: {V.Hint.bad(Some{m}, k) == None{} : Maybe<&2, Sl.Hint>}) -> Empty:
  match m:
    case V.Misnamed{b, j}:
      K.ft(Empty, Equal.cong(Maybe<&2, Sl.Hint>, Bool, x => Maybe.is_some(&2, Sl.Hint, x), V.Hint.bad(Some{V.Misnamed{b, j}}, k), None{}, e))

# x, y: the first misnamed one of the def before the change, and after it
def found(m: Maybe<&2, E.Known>, +n: Ctx.Name(), +x: Bad(), +y: Bad(), h: Keep<n, x, y>, +k: Ctx.Name(), g: Good(m, V.Hint.bad(x, k), n)) -> {E.Def.hint(False{}, m, u => V.Hint.bad(y, k)) == V.Hint.bad(y, k) : Maybe<&2, Sl.Hint>}:
  match m h g:
    case Some{E.Known.look{}} _ _:
      {==}
    case None{} Keep.gone{+mm, ex, _} g:
      Empty.absurd({None{} == V.Hint.bad(y, k) : Maybe<&2, Sl.Hint>}, none_bad(mm, k, (%ex : {V.Hint.bad(_, k) == None{} : Maybe<&2, Sl.Hint>}; g)))
    case None{} Keep.same{e} g:
      %e : {None{} == V.Hint.bad(_, k) : Maybe<&2, Sl.Hint>}
      Equal.sym(Maybe<&2, Sl.Hint>, V.Hint.bad(x, k), None{}, g)
    case Some{E.Known.stays{+h0}} Keep.gone{+mm, ex, e} Sp.And{eh, ne}:
      H.true_not({Some{h0} == V.Hint.bad(y, k) : Maybe<&2, Sl.Hint>}, Sd.Name.is_eq(N.Misnamed.k(mm), n), e,
        (%Equal.sym(Ctx.Name(), N.Misnamed.k(mm), Hint.k(h0), some_bad(mm, k, h0, (%ex : {V.Hint.bad(_, k) == Some{h0} : Maybe<&2, Sl.Hint>}; eh))) : Ctx.No(Sd.Name.is_eq(_, n)); ne))
    case Some{E.Known.stays{+h0}} Keep.same{e} Sp.And{eh, _}:
      %e : {Some{h0} == V.Hint.bad(_, k) : Maybe<&2, Sl.Hint>}
      Equal.sym(Maybe<&2, Sl.Hint>, V.Hint.bad(x, k), Some{h0}, eh)

def Right(d: Bk.Def, +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks()) -> Data:
  match d:
    case Bk.Def{+k, +T, +v, _}:
      {E.Def.hint(Y.Marks.has(k, gone), Know(k, t), u => V.Hint.bad(Mis(T, v, s), k)) == V.Hint.bad(Mis(T, v, s), k) : Maybe<&2, Sl.Hint>}

def Rights(ds: Ctx.Defs(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks()) -> Data:
  Sp.Every(Bk.Def, ds, d => Right(d, gone, t, s))

def again_is(ds: Ctx.Defs(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), h: Rights(ds, gone, t, s)) -> {E.Hints.again(ds, gone, t, s) == Bads(ds, s) : Hints()}:
  match ds h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +r} Sp.And{a, b}:
      %Equal.sym(Maybe<&2, Sl.Hint>, E.Def.hint(Y.Marks.has(k, gone), Know(k, t), u => V.Hint.bad(Mis(T, v, s), k)), V.Hint.bad(Mis(T, v, s), k), a) : {V.Hint.cons(_, E.Hints.again(r, gone, t, s)) == V.Hint.cons(V.Hint.bad(Mis(T, v, s), k), Bads(r, s)) : Hints()}
      Equal.cong(Hints(), Hints(), x => V.Hint.cons(V.Hint.bad(Mis(T, v, s), k), x), E.Hints.again(r, gone, t, s), Bads(r, s), again_is(r, gone, t, s, b))

# What the hints before the change say of a def that has not the changed name
def good(+i: D.Instance, +c: Sl.Change, +a: Ctx.Defs(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +ea: {Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}) == Sl.Instance.book(i) : Ctx.Defs()}, +ne: Ctx.No(Sd.Name.is_eq(Sl.Change.name(c), k))) ->
  Good(Know(k, E.Hints.known(Bads(Sl.Instance.book(i), A(i)), Sl.Change.name(c), B(i, c))), V.Hint.bad(Mis(T, v, A(i)), k), Sl.Change.name(c)):
  +n = Sl.Change.name(c)
  %ea : Good(Know(k, E.Hints.known(Bads(_, A(i)), n, B(i, c))), V.Hint.bad(Mis(T, v, A(i)), k), n)
  place(E.Mark.is_twice(At(k, B(i, c))), a, k, T, v, o, r, A(i), n, B(i, c), {==},
    (%Equal.sym(Ctx.Defs(), Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), Sl.Instance.book(i), ea) : Ctx.Is(Bool.or(E.Mark.is_twice(At(k, B(i, c))), Bool.not(Nat.is_gt(Count(_, k), 1n))))
      %count_same(i, c, k, ne) : Ctx.Is(Bool.or(E.Mark.is_twice(At(k, B(i, c))), Bool.not(Nat.is_gt(_, 1n))))
      %Equal.sym(Maybe<&2, Bool>, At(k, B(i, c)), H.Counted(Count(Next(i, c), k)), H.counted(Next(i, c), k)) : Ctx.Is(Bool.or(E.Mark.is_twice(_), Bool.not(Nat.is_gt(Count(Next(i, c), k), 1n))))
      twice_or(Count(Next(i, c), k))))

def Look(+n: Ctx.Name(), t: Nm.Trie<E.Known>) -> Nm.Trie<E.Known>:
  Nm.Trie.set(E.Known, n, Some{E.Known.look{}}, t)

# what the hints before the change say
def Said(+i: D.Instance, +c: Sl.Change) -> Nm.Trie<E.Known>:
  E.Hints.known(Bads(Sl.Instance.book(i), A(i)), Sl.Change.name(c), B(i, c))

def look_own(+k: Ctx.Name(), +n: Ctx.Name(), +t: Nm.Trie<E.Known>, -h: Maybe<&2, Sl.Hint>, e: Ctx.Is(Sd.Name.is_eq(k, n))) -> {E.Def.hint(False{}, Know(k, Look(n, t)), u => h) == h : Maybe<&2, Sl.Hint>}:
  %Np.name.eq(k, n, e) : {E.Def.hint(False{}, Know(k, Look(_, t)), u => h) == h : Maybe<&2, Sl.Hint>}
  %Equal.sym(Maybe<&2, E.Known>, Know(k, Look(k, t)), Some{E.Known.look{}}, Np.get.same(E.Known, k, Some{E.Known.look{}}, t)) : {E.Def.hint(False{}, _, u => h) == h : Maybe<&2, Sl.Hint>}
  {==}

# a def that was there, after a new def or a changed one
def put_right(b: Bool, +i: D.Instance, +c: Sl.Change, +a: Ctx.Defs(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +ea: {Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}) == Sl.Instance.book(i) : Ctx.Defs()}, +hn: Owns(i, c), +eb: {Sd.Name.is_eq(k, Sl.Change.name(c)) == b : Bool}) ->
  {E.Def.hint(False{}, Know(k, Look(Sl.Change.name(c), Said(i, c))), u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}:
  match b:
    case True{}:
      look_own(k, Sl.Change.name(c), Said(i, c), V.Hint.bad(Mis(T, v, B(i, c)), k), eb)
    case False{}:
      +n = Sl.Change.name(c)
      %Equal.sym(Maybe<&2, E.Known>, Know(k, Look(n, Said(i, c))), Know(k, Said(i, c)), Np.get.other(E.Known, k, n, Some{E.Known.look{}}, Said(i, c), eb)) :
        {E.Def.hint(False{}, _, u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}
      found(Know(k, Said(i, c)), n, Mis(T, v, A(i)), Mis(T, v, B(i, c)),
        term_keep(T, i, c, V.Term.bad(v, A(i), None{}), V.Term.bad(v, B(i, c), None{}), hn, term_keep(v, i, c, None{}, None{}, hn, Keep.same{{==}})), k,
        good(i, c, a, k, T, v, o, r, ea, Np.name.sym(k, n, eb)))

def put_rights(ds: Ctx.Defs(), +i: D.Instance, +c: Sl.Change, +a: Ctx.Defs(), +ea: {Eu.Back(a, ds) == Sl.Instance.book(i) : Ctx.Defs()}, +hn: Owns(i, c)) -> Rights(ds, Nm.Trie.empty{}, Look(Sl.Change.name(c), Said(i, c)), B(i, c)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      Sp.And{put_right(Sd.Name.is_eq(k, Sl.Change.name(c)), i, c, a, k, T, v, o, r, ea, hn, {==}), put_rights(r, i, c, Con{Bk.Def{k, T, v, o}, a}, ea, hn)}

# what the edit knows of a name, with the ones to look at. b: whether the name is one of these
type Looked<-k: Ctx.Name(), -t: Nm.Trie<E.Known>, -old: Nm.Trie<E.Known>, -b: Bool> is Data:
  Looked.yes{e: {Know(k, t) == Some{E.Known.look{}} : Maybe<&2, E.Known>}}
  Looked.no{e: {Know(k, t) == Know(k, old) : Maybe<&2, E.Known>}, eb: Ctx.No(b)}

def looked_if(b: Bool, +j: Ctx.Name(), +k: Ctx.Name(), +t: Nm.Trie<E.Known>, -old: Nm.Trie<E.Known>, -m: Bool, eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: Looked<k, t, old, m>) -> Looked<k, Look(j, t), old, Bool.or(b, m)>:
  match b h:
    case True{} _:
      Looked.yes{(%Equal.sym(Ctx.Name(), j, k, Np.name.eq(j, k, eb)) : {Know(k, Look(_, t)) == Some{E.Known.look{}} : Maybe<&2, E.Known>}; Np.get.same(E.Known, k, Some{E.Known.look{}}, t))}
    case False{} Looked.yes{e}:
      Looked.yes{Equal.trans(Maybe<&2, E.Known>, Know(k, Look(j, t)), Know(k, t), Some{E.Known.look{}}, Np.get.other(E.Known, k, j, Some{E.Known.look{}}, t, Np.name.sym(j, k, eb)), e)}
    case False{} Looked.no{e, em}:
      Looked.no{Equal.trans(Maybe<&2, E.Known>, Know(k, Look(j, t)), Know(k, t), Know(k, old), Np.get.other(E.Known, k, j, Some{E.Known.look{}}, t, Np.name.sym(j, k, eb)), e), em}

def looked(open: Ctx.Names(), +k: Ctx.Name(), +old: Nm.Trie<E.Known>) -> Looked<k, E.Looks.put(open, old), old, Th.Names.has(open, k)>:
  match open:
    case Nil{}:
      Looked.no{{==}, {==}}
    case Con{+j, +rest}:
      looked_if(Sd.Name.is_eq(j, k), j, k, E.Looks.put(rest, old), old, Th.Names.has(rest, k), {==}, looked(rest, k, old))

def clean_of(+gone: Ctx.Marks(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, eg: Ctx.No(Y.Marks.has(k, gone)), st: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>) -> Ctx.No(E.Def.hits(k, T, v, gone)):
  match st:
    case Lf.Stay.in{q}:
      q
    case Lf.Stay.out{e}:
      H.true_not(Ctx.No(E.Def.hits(k, T, v, gone)), Y.Marks.has(k, gone), e, eg)

# a def that stays when a def goes
def drop_right(g: Bool, -b: Bool, +i: D.Instance, +c: Sl.Change, +a: Ctx.Defs(), +k: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Ctx.Defs(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +ea: {Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}) == Sl.Instance.book(i) : Ctx.Defs()},
  +hg: Lf.In(gone, Sl.Change.name(c)), +eg: {Y.Marks.has(k, gone) == g : Bool}, l: Looked<k, t, Said(i, c), b>, st: {b == False{} : Bool} -> Ctx.No(Y.Marks.has(k, gone)) -> Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})>) ->
  {E.Def.hint(g, Know(k, t), u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}:
  match g l:
    case True{} _:
      {==}
    case False{} Looked.yes{e}:
      %Equal.sym(Maybe<&2, E.Known>, Know(k, t), Some{E.Known.look{}}, e) : {E.Def.hint(False{}, _, u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}
      {==}
    case False{} Looked.no{e, eb}:
      %Equal.sym(Maybe<&2, E.Known>, Know(k, t), Know(k, Said(i, c)), e) : {E.Def.hint(False{}, _, u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}
      +n = Sl.Change.name(c)
      +hc = clean_of(gone, k, T, v, o, eg, st(eb, eg))
      +hv = H.or_no_r(Y.Marks.has(k, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), hc)
      found(Know(k, Said(i, c)), n, Mis(T, v, A(i)), Mis(T, v, B(i, c)),
        Keep.same{term_same(T, i, c, gone, V.Term.bad(v, A(i), None{}), V.Term.bad(v, B(i, c), None{}), hg, H.or_no_l(E.Term.hits(T, gone), E.Term.hits(v, gone), hv),
          term_same(v, i, c, gone, None{}, None{}, hg, H.or_no_r(E.Term.hits(T, gone), E.Term.hits(v, gone), hv), {==}))}, k,
        good(i, c, a, k, T, v, o, r, ea, not_gone(Sd.Name.is_eq(n, k), k, n, gone, hg, eg, {==})))

def no_hole(b: Bool, +open: Ctx.Names(), +k: Ctx.Name(), +n: Ctx.Name(), eb: {Th.Names.has(open, k) == b : Bool}, ne: Ctx.No(Sd.Name.is_eq(k, n)), h: Ctx.No(Th.Names.has(Sl.Names.drop(open, n), k))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      H.true_not({True{} == False{} : Bool}, Th.Names.has(Sl.Names.drop(open, n), k), To.drop_has(open, n, k, ne, eb), h)
    case False{}:
      {==}

def drop_rights(ds: Ctx.Defs(), +open: Ctx.Names(), +w: List<&2, Bk.Term>, +i: D.Instance, +c: Sl.Change, +a: Ctx.Defs(), +gone: Ctx.Marks(), +ea: {Eu.Back(a, ds) == Sl.Instance.book(i) : Ctx.Defs()}, +hg: Lf.In(gone, Sl.Change.name(c)), st: Eu.Stays(D.Defs.fill(ds, open, w), gone)) ->
  Rights(ds, gone, E.Looks.put(Sl.Names.drop(open, Sl.Change.name(c)), Said(i, c)), B(i, c)):
  match ds st:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, xs}:
      +n = Sl.Change.name(c)
      Sp.And{drop_right(Y.Marks.has(k, gone), Th.Names.has(Sl.Names.drop(open, n), k), i, c, a, k, T, v, o, r, gone, E.Looks.put(Sl.Names.drop(open, n), Said(i, c)), ea, hg, {==}, looked(Sl.Names.drop(open, n), k, Said(i, c)),
          h => hk => (%H.body_closed(open, w, k, v, no_hole(Th.Names.has(open, k), open, k, n, {==}, Np.name.sym(n, k, not_gone(Sd.Name.is_eq(n, k), k, n, gone, hg, hk, {==})), h)) : Lf.Stay<gone, Bk.Def{k, T, _, o}, Lf.Clean(gone, Bk.Def{k, T, _, o})>; x)),
        drop_rights(r, open, w, i, c, Con{Bk.Def{k, T, v, o}, a}, gone, ea, hg, xs)}

# The book after the change
# -------------------------

def swap_if(b: Bool, +d: Bk.Def, +old: Bk.Def, +r: Ctx.Defs(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(Con{old, r}, gone, t, s), go: Right(d, gone, t, s) -> Rights(r, gone, t, s) -> Rights(Sl.Defs.swap(r, d), gone, t, s)) ->
  Rights(Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(r, d), r), gone, t, s):
  match b hs:
    case True{} Sp.And{_, y}:
      Sp.And{hd, y}
    case False{} Sp.And{x, y}:
      Sp.And{x, go(hd, y)}

def swap_all(ds: Ctx.Defs(), +d: Bk.Def, +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.swap(ds, d), gone, t, s):
  match ds:
    case Nil{}:
      Sp.And{hd, Unit{}}
    case Con{+old, +r}:
      swap_if(Sd.Name.is_eq(Sl.Def.name(old), Sl.Def.name(d)), d, old, r, gone, t, s, hd, hs, x => y => swap_all(r, d, gone, t, s, x, y))

def add_all(ds: Ctx.Defs(), +d: Bk.Def, +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.add(ds, d), gone, t, s):
  match ds hs:
    case Nil{} _:
      Sp.And{hd, Unit{}}
    case Con{+old, +r} Sp.And{x, y}:
      Sp.And{x, add_all(r, d, gone, t, s, hd, y)}

def put_all(b: Bool, +ds: Ctx.Defs(), +d: Bk.Def, +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.put.at(b, ds, d), gone, t, s):
  match b:
    case True{}:
      add_all(ds, d, gone, t, s, hd, hs)
    case False{}:
      swap_all(ds, d, gone, t, s, hd, hs)

def before_if(b: Bool, +d: Bk.Def, +old: Bk.Def, +r: Ctx.Defs(), +at: Ctx.Name(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(Con{old, r}, gone, t, s), go: Right(d, gone, t, s) -> Rights(r, gone, t, s) -> Rights(Sl.Defs.before(r, d, at), gone, t, s)) ->
  Rights(Sl.Defs.before.if(b, d, old, u => Sl.Defs.before(r, d, at), r), gone, t, s):
  match b hs:
    case True{} hs:
      Sp.And{hd, hs}
    case False{} Sp.And{x, y}:
      Sp.And{x, go(hd, y)}

def before_all(ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.before(ds, d, at), gone, t, s):
  match ds:
    case Nil{}:
      Sp.And{hd, Unit{}}
    case Con{+old, +r}:
      before_if(Sd.Name.is_eq(L.Def.name(old), at), d, old, r, at, gone, t, s, hd, hs, x => y => before_all(r, d, at, gone, t, s, x, y))

def insert_all(there: Nat, +ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.insert(there, ds, d, at), gone, t, s):
  match there:
    case 0n:
      before_all(ds, d, at, gone, t, s, hd, hs)
    case 1n+_:
      put_all(Nat.is_gt(Sl.Defs.count(ds, Sl.Def.name(d)), 1n), ds, d, gone, t, s, hd, hs)

def less_if(b: Bool, +d: Bk.Def, +r: Ctx.Defs(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), x: Right(d, gone, t, s), y: Rights(r, gone, t, s)) -> Rights(Sl.Defs.drop.if(b, d, r), gone, t, s):
  match b:
    case True{}:
      y
    case False{}:
      Sp.And{x, y}

def less_all(ds: Ctx.Defs(), +ks: Ctx.Names(), +gone: Ctx.Marks(), +t: Nm.Trie<E.Known>, +s: Ctx.Marks(), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.drop(ds, ks), gone, t, s):
  match ds hs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, y}:
      less_if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, Sl.Defs.drop(r, ks), gone, t, s, x, less_all(r, ks, gone, t, s, y))

# The names after the change
# --------------------------

# the names that the edit gives are the ones of the new book
def names_same(m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, em: {Nm.Trie.get(Bool, n, H.Known(ds)) == m : Maybe<&2, Bool>}) ->
  {E.Names.same.if(m, H.Known(ds), u => H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o}))) == H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}:
  match m:
    case Some{False{}}:
      +em2 = em
      %Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, em2)) : {H.Known(ds) == H.Known(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}
      %Equal.sym(Ctx.Names(), Sl.Defs.names(Sl.Defs.swap(ds, Bk.Def{n, T, v, o})), Sl.Defs.names(ds),
        Oe.swap_names(ds, n, T, v, o, Oe.there_of(ds, n, em2))) : {H.Known(ds) == V.Names.of(_) : Nm.Trie<Bool>}
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

# A def that the book has, and that is to go before another one
def there_put(c: Nat, +b: Bool, +ds: Ctx.Defs(), +d: Bk.Def, +at: Ctx.Name(), h: {H.Counted(c) == Some{b} : Maybe<&2, Bool>}) -> {Sl.Defs.put(ds, d) == Sl.Defs.insert(c, ds, d, at) : Ctx.Defs()}:
  match c:
    case 0n:
      K.ff({Sl.Defs.put(ds, d) == Sl.Defs.before(ds, d, at) : Ctx.Defs()}, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), None{}, Some{b}, h))
    case 1n+_:
      {==}

# The hints
# ---------

def none_some(-b: Bool, h: {None{} == Some{b} : Maybe<&2, Bool>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), None{}, Some{b}, h))

def once_twice(h: {Some{False{}} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m => E.Mark.is_twice(m), Some{False{}}, Some{True{}}, h))

def own_put_if(m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +em: {At(n, H.Known(ds)) == m : Maybe<&2, Bool>}, no: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty) -> Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})))>:
  match m:
    case None{}:
      Own.new{em}
    case Some{False{}}:
      Own.same{(%names_same(Some{False{}}, ds, n, T, v, o, em) : {At(n, H.Known(ds)) == At(n, _) : Maybe<&2, Bool>}; {==})}
    case Some{True{}}:
      Empty.absurd(Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})))>, no({==}))

def own_before(m: Maybe<&2, Bool>, +ds: Ctx.Defs(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +em: {At(n, H.Known(ds)) == m : Maybe<&2, Bool>}, no: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty) ->
  Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at)))>:
  match m:
    case None{}:
      Own.new{em}
    case Some{+b}:
      %there_put(Sl.Defs.count(ds, n), b, ds, Bk.Def{n, T, v, o}, at, (%H.counted(ds, n) : {_ == Some{b} : Maybe<&2, Bool>}; em)) : Own<At(n, H.Known(ds)), At(n, H.Known(_))>
      own_put_if(Some{b}, ds, n, T, v, o, em, no)

def new_right(+n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +t: Nm.Trie<E.Known>, +s: Ctx.Marks()) -> Right(Bk.Def{n, T, v, o}, Nm.Trie.empty{}, Look(n, t), s):
  look_own(n, n, t, V.Hint.bad(Mis(T, v, s), n), Np.name.refl(n))

def Now(i: D.Instance, +c: Sl.Change) -> Data:
  {E.Hints.again(Next(i, c), Nm.Trie.empty{}, Look(Sl.Change.name(c), Said(i, c)), B(i, c)) == Bads(Next(i, c), B(i, c)) : Hints()}

def put_ok(+ds: Ctx.Defs(), +open: Ctx.Names(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +hn: Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})))>) -> Now(D.Instance{ds, open}, Sl.Change.put{Bk.Def{n, T, v, o}, is_open}):
  +i : D.Instance = D.Instance{ds, open}
  +c : Sl.Change = Sl.Change.put{Bk.Def{n, T, v, o}, is_open}
  again_is(Next(i, c), Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c),
    put_all(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, Bk.Def{n, T, v, o}, Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c), new_right(n, T, v, o, Said(i, c), B(i, c)), put_rights(ds, i, c, Nil{}, {==}, hn)))

def before_ok(+ds: Ctx.Defs(), +open: Ctx.Names(), +n: Ctx.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Ctx.Name(), +is_open: Bool, +hn: Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at)))>) -> Now(D.Instance{ds, open}, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}):
  +i : D.Instance = D.Instance{ds, open}
  +c : Sl.Change = Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}
  again_is(Next(i, c), Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c),
    insert_all(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at, Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c), new_right(n, T, v, o, Said(i, c), B(i, c)), put_rights(ds, i, c, Nil{}, {==}, hn)))

def less_ok(m: Maybe<&2, Ctx.Marks()>, +ds: Ctx.Defs(), +open: Ctx.Names(), +n: Ctx.Name(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Defs.fill(ds, open, w)>, +em: {Sh.Shelf.gone(x, n) == m : Maybe<&2, Ctx.Marks()>}) ->
  {E.Hints.less(m, n, Bads(ds, H.Known(ds)), B(D.Instance{ds, open}, Sl.Change.drop{n}), D.Instance{Sl.Defs.drop(ds, [n]), Sl.Names.drop(open, n)}) == Bads(Sl.Defs.drop(ds, [n]), B(D.Instance{ds, open}, Sl.Change.drop{n})) : Hints()}:
  match m:
    case None{}:
      {==}
    case Some{+g}:
      +i : D.Instance = D.Instance{ds, open}
      +c : Sl.Change = Sl.Change.drop{n}
      +wk = Eu.walk(x, n, g, em)
      +t = E.Looks.put(Sl.Names.drop(open, n), Said(i, c))
      again_is(Sl.Defs.drop(ds, [n]), g, t, B(i, c), less_all(ds, [n], g, t, B(i, c),
        drop_rights(ds, open, w, i, c, Nil{}, g, {==}, Eu.gone_n(x, n, g, wk, Eu.Rf(x), {==}), Eu.stays_all(x, D.Defs.fill(ds, open, w), ex, n, g, wk))))

def hints_if(m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +em: {At(Sl.Change.name(c), A(i)) == m : Maybe<&2, Bool>}) ->
  {E.Hints.change(m, c, Bads(Sl.Instance.book(i), A(i)), u => Sh.Shelf.gone(x, Sl.Change.name(c)), B(i, c), Sl.Instance.change(i, c)) == Bads(Next(i, c), B(i, c)) : Hints()}:
  match m i c:
    case Some{True{}} _ _:
      {==}
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.drop{+n}:
      less_ok(Sh.Shelf.gone(x, n), ds, open, n, w, x, ex, {==})
    case None{} D.Instance{+ds, +open} Sl.Change.drop{+n}:
      %Equal.sym(Ctx.Defs(), Sl.Defs.drop(ds, [n]), ds, Es.less_none(ds, n, Es.none_zero(Sl.Defs.count(ds, n), (%H.counted(ds, n) : {_ == None{} : Maybe<&2, Bool>}; em)))) : {Bads(ds, H.Known(ds)) == Bads(_, H.Known(_)) : Hints()}
      {==}
    case None{} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      put_ok(ds, open, n, T, v, o, is_open, own_put_if(None{}, ds, n, T, v, o, em, h => none_some(True{}, h)))
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      put_ok(ds, open, n, T, v, o, is_open, own_put_if(Some{False{}}, ds, n, T, v, o, em, h => once_twice(h)))
    case None{} D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open}:
      before_ok(ds, open, n, T, v, o, at, is_open, own_before(None{}, ds, n, T, v, o, at, em, h => none_some(True{}, h)))
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open}:
      before_ok(ds, open, n, T, v, o, at, is_open, own_before(Some{False{}}, ds, n, T, v, o, at, em, h => once_twice(h)))

# names, bad: before the change. x: a shelf with a world of the instance before the change
def hints_ok(+i: D.Instance, +c: Sl.Change, +bad: Hints(), +names: Ctx.Marks(), +names2: Ctx.Marks(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +en: {names == A(i) : Ctx.Marks()}, eb: {bad == Bads(Sl.Instance.book(i), names) : Hints()}, e2: {names2 == B(i, c) : Ctx.Marks()}) ->
  {E.Hints.change(At(Sl.Change.name(c), names), c, bad, u => Sh.Shelf.gone(x, Sl.Change.name(c)), names2, Sl.Instance.change(i, c)) == Bads(Next(i, c), names2) : Hints()}:
  %Equal.sym(Hints(), bad, Bads(Sl.Instance.book(i), names), eb) : {E.Hints.change(At(Sl.Change.name(c), names), c, _, u => Sh.Shelf.gone(x, Sl.Change.name(c)), names2, Sl.Instance.change(i, c)) == Bads(Next(i, c), names2) : Hints()}
  %Equal.sym(Ctx.Marks(), names, A(i), en) : {E.Hints.change(At(Sl.Change.name(c), _), c, Bads(Sl.Instance.book(i), _), u => Sh.Shelf.gone(x, Sl.Change.name(c)), names2, Sl.Instance.change(i, c)) == Bads(Next(i, c), names2) : Hints()}
  %Equal.sym(Ctx.Marks(), names2, B(i, c), e2) : {E.Hints.change(At(Sl.Change.name(c), A(i)), c, Bads(Sl.Instance.book(i), A(i)), u => Sh.Shelf.gone(x, Sl.Change.name(c)), _, Sl.Instance.change(i, c)) == Bads(Next(i, c), _) : Hints()}
  hints_if(At(Sl.Change.name(c), A(i)), i, c, w, x, ex, {==})
