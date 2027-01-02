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
import ../../../Shared/proofs/split.bend as By

# The hints for the misnamed after an edit
# ========================================
#
# An edit looks only at the defs whose hint can change (E.Hints.change). This gives what a new look at the whole book
# gives (V.Hints.bad).

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Marks() -> Data:
  Nm.Trie<Bool>

def Bad() -> Data:
  Maybe<&2, V.Misnamed>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# the book after the change
def Next(i: D.Instance, c: Sl.Change) -> Defs():
  Sl.Instance.book(Sl.Instance.change(i, c))

# the names before the change, and after it
def A(i: D.Instance) -> Marks():
  H.Known(Sl.Instance.book(i))

def B(i: D.Instance, c: Sl.Change) -> Marks():
  H.Known(Next(i, c))

def At(+k: Name(), s: Marks()) -> Maybe<&2, Bool>:
  Nm.Trie.get(Bool, k, s)

# The names but the changed one stay
# ----------------------------------

def Count(ds: Defs(), +k: Name()) -> Nat:
  Sl.Defs.count(ds, k)

def if_cong(b: Bool, -x: Nat, -y: Nat, e: {x == y : Nat}) -> {Sl.Defs.count.if(b, x) == Sl.Defs.count.if(b, y) : Nat}:
  Equal.cong(Nat, Nat, n => Sl.Defs.count.if(b, n), x, y, e)

# d has another name than k
def past(+d: Bk.Def, -r: Defs(), +k: Name(), h: Not(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Con{d, r}, k) == Count(r, k) : Nat}:
  match d:
    case Bk.Def{n, _, _, _}:
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, h) : {Sl.Defs.count.if(_, Count(r, k)) == Count(r, k) : Nat}
      {==}

def swap_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +r: Defs(), +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k)), eb: {Sd.Name.is_eq(L.Def.name(old), L.Def.name(d)) == b : Bool}, ih: {Count(Sl.Defs.swap(r, d), k) == Count(r, k) : Nat}) ->
  {Count(Sl.Defs.put.if(b, d, old, u => Sl.Defs.swap(r, d), r), k) == Count(Con{old, r}, k) : Nat}:
  match b d old:
    case True{} Bk.Def{+n, +T, +v, +o} Bk.Def{+m, +T2, +v2, +o2}:
      Equal.trans(Nat, Count(Con{d, r}, k), Count(r, k), Count(Con{old, r}, k), past(d, r, k, ne),
        Equal.sym(Nat, Count(Con{old, r}, k), Count(r, k), past(old, r, k, (%Equal.sym(Name(), m, n, Np.name.eq(m, n, eb)) : Not(Sd.Name.is_eq(_, k)); ne))))
    case False{} +d Bk.Def{+m, +T2, _, _}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.swap(r, d), k), Count(r, k), ih)

def count_swap(ds: Defs(), +d: Bk.Def, +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.swap(ds, d), k) == Count(ds, k) : Nat}:
  match ds d:
    case Nil{} +d:
      past(d, ds, k, ne)
    case Con{Bk.Def{+m, +T2, +v2, +o2}, +r} Bk.Def{+n, +T, +v, +o}:
      swap_step(Sd.Name.is_eq(m, n), d, Bk.Def{m, T2, v2, o2}, r, k, ne, {==}, count_swap(r, d, k, ne))

def count_add(ds: Defs(), +d: Bk.Def, +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.add(ds, d), k) == Count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      past(d, ds, k, ne)
    case Con{Bk.Def{+m, +T2, _, _}, +r}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.add(r, d), k), Count(r, k), count_add(r, d, k, ne))

def count_put(b: Bool, +ds: Defs(), +d: Bk.Def, +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.put.at(b, ds, d), k) == Count(ds, k) : Nat}:
  match b:
    case True{}:
      count_add(ds, d, k, ne)
    case False{}:
      count_swap(ds, d, k, ne)

def before_step(b: Bool, +d: Bk.Def, +old: Bk.Def, +r: Defs(), +at: Name(), +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k)), ih: {Count(Sl.Defs.before(r, d, at), k) == Count(r, k) : Nat}) ->
  {Count(Sl.Defs.before.if(b, d, old, u => Sl.Defs.before(r, d, at), r), k) == Count(Con{old, r}, k) : Nat}:
  match b old:
    case True{} +old:
      past(d, Con{old, r}, k, ne)
    case False{} Bk.Def{+m, +T2, _, _}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.before(r, d, at), k), Count(r, k), ih)

def count_before(ds: Defs(), +d: Bk.Def, +at: Name(), +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.before(ds, d, at), k) == Count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      past(d, ds, k, ne)
    case Con{+old, +r}:
      before_step(Sd.Name.is_eq(L.Def.name(old), at), d, old, r, at, k, ne, count_before(r, d, at, k, ne))

def count_insert(there: Nat, +ds: Defs(), +d: Bk.Def, +at: Name(), +k: Name(), +ne: Not(Sd.Name.is_eq(L.Def.name(d), k))) -> {Count(Sl.Defs.insert(there, ds, d, at), k) == Count(ds, k) : Nat}:
  match there d:
    case 0n +d:
      count_before(ds, d, at, k, ne)
    case 1n+_ Bk.Def{+n, +T, +v, +o}:
      count_put(Nat.is_gt(Count(ds, n), 1n), ds, d, k, ne)

def drop_step(b: Bool, +d: Bk.Def, +r: Defs(), +n: Name(), +k: Name(), +ne: Not(Sd.Name.is_eq(n, k)), eb: {Bool.or(Sd.Name.is_eq(n, L.Def.name(d)), False{}) == b : Bool}, ih: {Count(Sl.Defs.drop(r, [n]), k) == Count(r, k) : Nat}) ->
  {Count(Sl.Defs.drop.if(b, d, Sl.Defs.drop(r, [n])), k) == Count(Con{d, r}, k) : Nat}:
  match b d:
    case True{} +d:
      Equal.trans(Nat, Count(Sl.Defs.drop(r, [n]), k), Count(r, k), Count(Con{d, r}, k), ih, Equal.sym(Nat, Count(Con{d, r}, k), Count(r, k), past(d, r, k,
        (%Np.name.eq(n, L.Def.name(d), By.bool(Sd.Name.is_eq(n, L.Def.name(d)), a => @h: Is(Bool.or(a, False{})) -> Is(a), h => {==}, h => h)(eb)) : Not(Sd.Name.is_eq(_, k)); ne))))
    case False{} Bk.Def{+m, +T2, _, _}:
      if_cong(Sd.Name.is_eq(m, k), Count(Sl.Defs.drop(r, [n]), k), Count(r, k), ih)

def count_drop(ds: Defs(), +n: Name(), +k: Name(), +ne: Not(Sd.Name.is_eq(n, k))) -> {Count(Sl.Defs.drop(ds, [n]), k) == Count(ds, k) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+m, +T, +v, +o}, +r}:
      drop_step(Th.Names.has([n], m), Bk.Def{m, T, v, o}, r, n, k, ne, {==}, count_drop(r, n, k, ne))

def count_same(i: D.Instance, c: Sl.Change, +k: Name(), +ne: Not(Sd.Name.is_eq(Sl.Change.name(c), k))) -> {Count(Next(i, c), k) == Count(Sl.Instance.book(i), k) : Nat}:
  match i c:
    case D.Instance{+ds, _} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, _}:
      count_put(Nat.is_gt(Count(ds, n), 1n), ds, Bk.Def{n, T, v, o}, k, ne)
    case D.Instance{+ds, _} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, _}:
      count_insert(Count(ds, n), ds, Bk.Def{n, T, v, o}, at, k, ne)
    case D.Instance{+ds, _} Sl.Change.drop{+n}:
      count_drop(ds, n, k, ne)

def alike(+i: D.Instance, +c: Sl.Change, +k: Name(), +ne: Not(Sd.Name.is_eq(Sl.Change.name(c), k))) -> {At(k, A(i)) == At(k, B(i, c)) : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Bool>, At(k, A(i)), H.Counted(Count(Sl.Instance.book(i), k)), H.counted(Sl.Instance.book(i), k)) : {_ == At(k, B(i, c)) : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Bool>, At(k, B(i, c)), H.Counted(Count(Next(i, c), k)), H.counted(Next(i, c), k)) : {H.Counted(Count(Sl.Instance.book(i), k)) == _ : Maybe<&2, Bool>}
  %count_same(i, c, k, ne) : {H.Counted(_) == H.Counted(Count(Next(i, c), k)) : Maybe<&2, Bool>}
  {==}

# The misnamed one of a term
# --------------------------

# a new def n, or one in the place of another: the first misnamed one of a term stays, but for the name n
type Keep<-n: Name(), -x: Bad(), -y: Bad()> is Data:
  Keep.gone{m: V.Misnamed, ex: {x == Some{m} : Bad()}, e: Is(Sd.Name.is_eq(N.Misnamed.k(m), n))}
  Keep.same{e: {x == y : Bad()}}

# the book had no def of the name, or has it as before
type Own<-x: Maybe<&2, Bool>, -y: Maybe<&2, Bool>> is Data:
  Own.new{e: {x == None{} : Maybe<&2, Bool>}}
  Own.same{e: {x == y : Maybe<&2, Bool>}}

def look_same(m: Maybe<&2, Bool>, -m2: Maybe<&2, Bool>, e: {m == m2 : Maybe<&2, Bool>}, -n: Name(), -k: Name(), -r: Bad(), -r2: Bad(), h: Keep<n, r, r2>) -> Keep<n, V.Name.bad(m, k, r), V.Name.bad(m2, k, r2)>:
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

def Owns(i: D.Instance, +c: Sl.Change) -> Data:
  Own<At(Sl.Change.name(c), A(i)), At(Sl.Change.name(c), B(i, c))>

def term_keep(t: Bk.Term, +i: D.Instance, +c: Sl.Change, -r: Bad(), -r2: Bad(), +hn: Owns(i, c), +h: Keep<Sl.Change.name(c), r, r2>) -> Keep<Sl.Change.name(c), V.Term.bad(t, A(i), r), V.Term.bad(t, B(i, c), r2)>:
  match t:
    case Bk.Term.Ref{+k}:
      By.bool.of(Sd.Name.is_eq(k, Sl.Change.name(c)), b => Keep<Sl.Change.name(c), V.Name.bad(At(k, A(i)), k, r), V.Name.bad(At(k, B(i, c)), k, r2)>, +eb => (+n = Sl.Change.name(c); {\{Own.new: e => Keep.gone{V.Misnamed{False{}, k}, (%Equal.sym(Maybe<&2, Bool>, At(k, A(i)), None{}, e) : {V.Name.bad(_, k, r) == Some{V.Misnamed{False{}, k}} : Bad()}; {==}), eb}; \{Own.same: e => look_same(At(k, A(i)), At(k, B(i, c)), e, n, k, r, r2, h); \{}}} : @hn2: Own<At(k, A(i)), At(k, B(i, c))> -> Keep<n, V.Name.bad(At(k, A(i)), k, r), V.Name.bad(At(k, B(i, c)), k, r2)>}((%Equal.sym(Name(), k, n, Np.name.eq(k, n, eb)) : Own<At(_, A(i)), At(_, B(i, c))>; hn))), +eb => look_same(At(k, A(i)), At(k, B(i, c)), alike(i, c, k, Np.name.sym(k, Sl.Change.name(c), eb)), Sl.Change.name(c), k, r, r2, h))
    case Bk.Term.Ann{+x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Let{_, +x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Typ{+x1}:
      term_keep(x1, i, c, r, r2, hn, h)
    case Bk.Term.Min{+x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.All{_, +x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Lam{_, +x1}:
      term_keep(x1, i, c, r, r2, hn, h)
    case Bk.Term.App{_, +x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Sig{_, +x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Tup{_, +x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Prj{+x1}:
      term_keep(x1, i, c, r, r2, hn, h)
    case Bk.Term.Mat{_, +x1, +x2}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hn, term_keep(x2, i, c, r, r2, hn, h))
    case Bk.Term.Eql{+x1, +x2, +x3}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), V.Term.bad(x3, A(i), r)), V.Term.bad(x2, B(i, c), V.Term.bad(x3, B(i, c), r2)), hn, term_keep(x2, i, c, V.Term.bad(x3, A(i), r), V.Term.bad(x3, B(i, c), r2), hn, term_keep(x3, i, c, r, r2, hn, h)))
    case Bk.Term.Rwt{+x1, +x2, +x3}:
      term_keep(x1, i, c, V.Term.bad(x2, A(i), V.Term.bad(x3, A(i), r)), V.Term.bad(x2, B(i, c), V.Term.bad(x3, B(i, c), r2)), hn, term_keep(x2, i, c, V.Term.bad(x3, A(i), r), V.Term.bad(x3, B(i, c), r2), hn, term_keep(x3, i, c, r, r2, hn, h)))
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

# A term that names nothing that goes
# -----------------------------------

def not_gone(b: Bool, +k: Name(), +n: Name(), -g: Marks(), hg: Lf.In(g, n), h: Not(Y.Marks.has(k, g)), eb: {Sd.Name.is_eq(n, k) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({b == False{} : Bool}, Equal.trans(Bool, False{}, Y.Marks.has(k, g), b, Equal.sym(Bool, Y.Marks.has(k, g), False{}, h), (%Np.name.eq(n, k, eb) : Lf.In(g, _); hg)))
    case False{}:
      {==}

def term_same(t: Bk.Term, +i: D.Instance, +c: Sl.Change, +g: Marks(), -r: Bad(), -r2: Bad(), +hg: Lf.In(g, Sl.Change.name(c)), +h: Not(E.Term.hits(t, g)), e: {r == r2 : Bad()}) -> {V.Term.bad(t, A(i), r) == V.Term.bad(t, B(i, c), r2) : Bad()}:
  match t:
    case Bk.Term.Ref{+k}:
      +n = Sl.Change.name(c)
      %e : {V.Name.bad(At(k, A(i)), k, r) == V.Name.bad(At(k, B(i, c)), k, _) : Bad()}
      %alike(i, c, k, not_gone(Sd.Name.is_eq(n, k), k, n, g, hg, h, {==})) : {V.Name.bad(At(k, A(i)), k, r) == V.Name.bad(_, k, r) : Bad()}
      {==}
    case Bk.Term.Ann{+x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Let{_, +x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Typ{+x1}:
      term_same(x1, i, c, g, r, r2, hg, h, e)
    case Bk.Term.Min{+x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.All{_, +x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Lam{_, +x1}:
      term_same(x1, i, c, g, r, r2, hg, h, e)
    case Bk.Term.App{_, +x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Sig{_, +x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Tup{_, +x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Prj{+x1}:
      term_same(x1, i, c, g, r, r2, hg, h, e)
    case Bk.Term.Mat{_, +x1, +x2}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), r), V.Term.bad(x2, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x1, g), E.Term.hits(x2, g), h), term_same(x2, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x1, g), E.Term.hits(x2, g), h), e))
    case Bk.Term.Eql{+x1, +x2, +x3}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), V.Term.bad(x3, A(i), r)), V.Term.bad(x2, B(i, c), V.Term.bad(x3, B(i, c), r2)), hg, H.or_no_l(E.Term.hits(x1, g), Bool.or(E.Term.hits(x2, g), E.Term.hits(x3, g)), h), term_same(x2, i, c, g, V.Term.bad(x3, A(i), r), V.Term.bad(x3, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x2, g), E.Term.hits(x3, g), H.or_no_r(E.Term.hits(x1, g), Bool.or(E.Term.hits(x2, g), E.Term.hits(x3, g)), h)), term_same(x3, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x2, g), E.Term.hits(x3, g), H.or_no_r(E.Term.hits(x1, g), Bool.or(E.Term.hits(x2, g), E.Term.hits(x3, g)), h)), e)))
    case Bk.Term.Rwt{+x1, +x2, +x3}:
      term_same(x1, i, c, g, V.Term.bad(x2, A(i), V.Term.bad(x3, A(i), r)), V.Term.bad(x2, B(i, c), V.Term.bad(x3, B(i, c), r2)), hg, H.or_no_l(E.Term.hits(x1, g), Bool.or(E.Term.hits(x2, g), E.Term.hits(x3, g)), h), term_same(x2, i, c, g, V.Term.bad(x3, A(i), r), V.Term.bad(x3, B(i, c), r2), hg, H.or_no_l(E.Term.hits(x2, g), E.Term.hits(x3, g), H.or_no_r(E.Term.hits(x1, g), Bool.or(E.Term.hits(x2, g), E.Term.hits(x3, g)), h)), term_same(x3, i, c, g, r, r2, hg, H.or_no_r(E.Term.hits(x2, g), E.Term.hits(x3, g), H.or_no_r(E.Term.hits(x1, g), Bool.or(E.Term.hits(x2, g), E.Term.hits(x3, g)), h)), e)))
    case Bk.Term.Var{_}:
      e
    case Bk.Term.Enu{_}:
      e
    case Bk.Term.Lab{_}:
      e
    case Bk.Term.Efq{}:
      e
    case Bk.Term.Rfl{}:
      e

# What the hints before the change say of a def
# ---------------------------------------------

def Know(k: Name(), t: Nm.Trie<E.Known>) -> Maybe<&2, E.Known>:
  Nm.Trie.get(E.Known, k, t)

def Hint.k(h: Sl.Hint) -> Name():
  match h:
    case Sl.Hint.missing{_, k}:
      k
    case Sl.Hint.twice{_, k}:
      k
    case _:
      Nil{}

# m: what is known of a def with the hint h
def Good(m: Maybe<&2, E.Known>, h: Maybe<&2, Sl.Hint>, n: Name()) -> Data:
  match m:
    case None{}:
      {h == m : Maybe<&2, Sl.Hint>}
    case Some{E.Known.look{}}:
      Unit
    case Some{E.Known.stays{+h0}}:
      Sp.And<{h == Some{h0} : Maybe<&2, Sl.Hint>}, Not(Sd.Name.is_eq(Hint.k(h0), n))>

def Of(+j: Name(), +n: Name(), +k: Name(), +s: Marks(), h: Sl.Hint) -> E.Known:
  E.Known.if(Bool.not(Bool.or(Sd.Name.is_eq(j, n), E.Mark.is_twice(At(k, s)))), h)

# the hint of the def k0 is put. When the names are the same, the book has two defs of the name
def put_step(b: Bool, +k0: Name(), +k: Name(), +j: Name(), +h0: Sl.Hint, +t: Nm.Trie<E.Known>, +n: Name(), +s: Marks(), -h: Maybe<&2, Sl.Hint>, +eb: {Sd.Name.is_eq(k, k0) == b : Bool}, tw: Is(Bool.or(Bool.not(b), E.Mark.is_twice(At(k, s)))), g: Good(Know(k, t), h, n)) ->
  Good(Know(k, Nm.Trie.set(E.Known, k0, Some{Of(j, n, k0, s, h0)}, t)), h, n):
  match b:
    case False{}:
      %Equal.sym(Maybe<&2, E.Known>, Know(k, Nm.Trie.set(E.Known, k0, Some{Of(j, n, k0, s, h0)}, t)), Know(k, t), Np.get.other(E.Known, k, k0, Some{Of(j, n, k0, s, h0)}, t, eb)) : Good(_, h, n)
      g
    case True{}:
      %Np.name.eq(k, k0, eb) : Good(Know(k, Nm.Trie.set(E.Known, _, Some{Of(j, n, _, s, h0)}, t)), h, n)
      %Equal.sym(Maybe<&2, E.Known>, Know(k, Nm.Trie.set(E.Known, k, Some{Of(j, n, k, s, h0)}, t)), Some{Of(j, n, k, s, h0)}, Np.get.same(E.Known, k, Some{Of(j, n, k, s, h0)}, t)) : Good(_, h, n)
      %Equal.sym(Bool, E.Mark.is_twice(At(k, s)), True{}, tw) : Good(Some{E.Known.if(Bool.not(Bool.or(Sd.Name.is_eq(j, n), _)), h0)}, h, n)
      %Equal.sym(Bool, Bool.or(Sd.Name.is_eq(j, n), True{}), True{}, K.or.t(Sd.Name.is_eq(j, n))) : Good(Some{E.Known.if(Bool.not(_), h0)}, h, n)
      Unit{}

def bad_step(m: Bad(), +b: Bool, +k0: Name(), +k: Name(), +hs: Hints(), +n: Name(), +s: Marks(), -h: Maybe<&2, Sl.Hint>, eb: {Sd.Name.is_eq(k, k0) == b : Bool}, tw: Is(Bool.or(Bool.not(b), E.Mark.is_twice(At(k, s)))), g: Good(Know(k, E.Hints.known(hs, n, s)), h, n)) ->
  Good(Know(k, E.Hints.known(V.Hint.cons(V.Hint.bad(m, k0), hs), n, s)), h, n):
  match m:
    case None{}:
      g
    case Some{V.Misnamed{True{}, +j}}:
      put_step(b, k0, k, j, Sl.Hint.twice{Some{k0}, j}, E.Hints.known(hs, n, s), n, s, h, eb, tw, g)
    case Some{V.Misnamed{False{}, +j}}:
      put_step(b, k0, k, j, Sl.Hint.missing{Some{k0}, j}, E.Hints.known(hs, n, s), n, s, h, eb, tw, g)

def own_put(+k: Name(), +h0: Sl.Hint, +t: Nm.Trie<E.Known>, +n: Name(), +s: Marks()) -> Good(Know(k, Nm.Trie.set(E.Known, k, Some{Of(Hint.k(h0), n, k, s, h0)}, t)), Some{h0}, n):
  %Equal.sym(Maybe<&2, E.Known>, Know(k, Nm.Trie.set(E.Known, k, Some{Of(Hint.k(h0), n, k, s, h0)}, t)), Some{Of(Hint.k(h0), n, k, s, h0)}, Np.get.same(E.Known, k, Some{Of(Hint.k(h0), n, k, s, h0)}, t)) : Good(_, Some{h0}, n)
  +a = Sd.Name.is_eq(Hint.k(h0), n)
  +tw = E.Mark.is_twice(At(k, s))
  By.bool.of(Bool.or(a, tw), z => Good(Some{E.Known.if(Bool.not(z), h0)}, Some{h0}, n), ez => Unit{}, ez => Sp.And{{==}, Equal.trans(Bool, Sd.Name.is_eq(Hint.k(h0), n), a, False{}, {==}, H.or_no_l(a, tw, ez))})

# the hint of the def itself, before the ones that say nothing of its name
def own_step(m: Bad(), +k: Name(), +hs: Hints(), +n: Name(), +s: Marks(), q: Good(Know(k, E.Hints.known(hs, n, s)), None{}, n)) -> Good(Know(k, E.Hints.known(V.Hint.cons(V.Hint.bad(m, k), hs), n, s)), V.Hint.bad(m, k), n):
  match m:
    case None{}:
      q
    case Some{V.Misnamed{True{}, +j}}:
      own_put(k, Sl.Hint.twice{Some{k}, j}, E.Hints.known(hs, n, s), n, s)
    case Some{V.Misnamed{False{}, +j}}:
      own_put(k, Sl.Hint.missing{Some{k}, j}, E.Hints.known(hs, n, s), n, s)

# no def of the name k, or the book has two of it
def Alone(ds: Defs(), +k: Name(), +s: Marks()) -> Data:
  Sp.Every(Bk.Def, ds, d => Is(Bool.or(Bool.not(Sd.Name.is_eq(k, L.Def.name(d))), E.Mark.is_twice(At(k, s)))))

def Bads(ds: Defs(), +a: Marks()) -> Hints():
  V.Hints.bad(ds, a)

def Mis(T: Bk.Term, v: Bk.Term, +a: Marks()) -> Bad():
  V.Term.bad(T, a, V.Term.bad(v, a, None{}))

def quiet(ds: Defs(), +k: Name(), +a: Marks(), +n: Name(), +s: Marks(), al: Alone(ds, k, s)) -> Good(Know(k, E.Hints.known(Bads(ds, a), n, s)), None{}, n):
  match ds al:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+m, +T, +v, _}, +r} Sp.And{x, xs}:
      bad_step(Mis(T, v, a), Sd.Name.is_eq(k, m), m, k, Bads(r, a), n, s, None{}, {==}, x, quiet(r, k, a, n, s, xs))

def back(ds: Defs(), +xs: Defs(), +k: Name(), +a: Marks(), +n: Name(), +s: Marks(), +h: Maybe<&2, Sl.Hint>, al: Alone(ds, k, s), g: Good(Know(k, E.Hints.known(Bads(xs, a), n, s)), h, n)) -> Good(Know(k, E.Hints.known(Bads(Eu.Back(ds, xs), a), n, s)), h, n):
  match ds al:
    case Nil{} _:
      g
    case Con{Bk.Def{+m, +T, +v, +o}, +r} Sp.And{x, more}:
      back(r, Con{Bk.Def{m, T, v, o}, xs}, k, a, n, s, h, more, bad_step(Mis(T, v, a), Sd.Name.is_eq(k, m), m, k, Bads(xs, a), n, s, h, {==}, x, g))

# Which defs have the name
# ------------------------

def alone_yes(ds: Defs(), +k: Name(), +s: Marks(), +h: Is(E.Mark.is_twice(At(k, s)))) -> Alone(ds, k, s):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +r}:
      Sp.And{(%Equal.sym(Bool, E.Mark.is_twice(At(k, s)), True{}, h) : Is(Bool.or(Bool.not(Sd.Name.is_eq(k, L.Def.name(d))), _)); K.or.t(Bool.not(Sd.Name.is_eq(k, L.Def.name(d))))), alone_yes(r, k, s, h)}

def other_name(+m: Name(), +k: Name(), -t: Bool, h: Not(Sd.Name.is_eq(m, k))) -> Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), t)):
  %Equal.sym(Bool, Sd.Name.is_eq(k, m), False{}, Np.name.sym(m, k, h)) : Is(Bool.or(Bool.not(_), t))
  {==}

def alone_none(ds: Defs(), +k: Name(), +s: Marks(), h: {Count(ds, k) == 0n : Nat}) -> Alone(ds, k, s):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+m, _, _, _}, +r}:
      {\{Sp.And: a => b2 => Sp.And{other_name(m, k, E.Mark.is_twice(At(k, s)), a), alone_none(r, k, s, b2)}; \{}} : @x3: Sp.And<Not(Sd.Name.is_eq(m, k)), {Count(r, k) == 0n : Nat}> -> Sp.And<Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), E.Mark.is_twice(At(k, s)))), Alone(r, k, s)>}(By.bool(Sd.Name.is_eq(m, k), b => @h2: {Sl.Defs.count.if(b, Count(r, k)) == 0n : Nat} -> Sp.And<Not(b), {Count(r, k) == 0n : Nat}>, h2 => K.ft(Sp.And<Not(True{}), {Count(r, k) == 0n : Nat}>, Equal.cong(Nat, Bool, x2 => Nat.is_lt(0n, x2), 1n+Count(r, k), 0n, h2)), h2 => Sp.And{{==}, h2})(h))

def back_gt(ds: Defs(), +xs: Defs(), +k: Name(), h: Is(Nat.is_gt(Count(xs, k), 1n))) -> Is(Nat.is_gt(Count(Eu.Back(ds, xs), k), 1n)):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+m, +T, +v, +o}, +r}:
      back_gt(r, Con{Bk.Def{m, T, v, o}, xs}, k, {\{True: \{Zero: h2 => K.ff(Is(Nat.is_gt(1n, 1n)), h2); \{Succ: _ => h2 => {==}; \{}}}; \{False: c2 => h2 => h2; \{}}} : @b2: Bool -> @c3: Nat -> @h2: Is(Nat.is_gt(c3, 1n)) -> Is(Nat.is_gt(Sl.Defs.count.if(b2, c3), 1n))}(Sd.Name.is_eq(m, k), Count(xs, k), h))

def alone_back(ds: Defs(), +xs: Defs(), +k: Name(), +s: Marks(), +c: Nat, +h1: {Count(xs, k) == 1n+c : Nat}, +h: Not(Nat.is_gt(Count(Eu.Back(ds, xs), k), 1n))) -> Alone(ds, k, s):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+m, +T, +v, +o}, +r}:
      By.bool.of(Sd.Name.is_eq(m, k), b => Sp.And<Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), E.Mark.is_twice(At(k, s)))), Alone(r, k, s)>, +eb => H.true_not(Sp.And<Is(Bool.or(Bool.not(Sd.Name.is_eq(k, m)), E.Mark.is_twice(At(k, s)))), Alone(r, k, s)>, Nat.is_gt(Count(Eu.Back(r, Con{Bk.Def{m, T, v, o}, xs}), k), 1n), back_gt(r, Con{Bk.Def{m, T, v, o}, xs}, k, (%Equal.sym(Bool, Sd.Name.is_eq(m, k), True{}, eb) : Is(Nat.is_gt(Sl.Defs.count.if(_, Count(xs, k)), 1n)) %Equal.sym(Nat, Count(xs, k), 1n+c, h1) : Is(Nat.is_gt(1n+_, 1n)) {==})), h), +eb => Sp.And{other_name(m, k, E.Mark.is_twice(At(k, s)), eb), alone_back(r, Con{Bk.Def{m, T, v, o}, xs}, k, s, c, (%Equal.sym(Bool, Sd.Name.is_eq(m, k), False{}, eb) : {Sl.Defs.count.if(_, Count(xs, k)) == 1n+c : Nat}; h1), h)})

def twice_or(c: Nat) -> Is(Bool.or(E.Mark.is_twice(H.Counted(c)), Bool.not(Nat.is_gt(c, 1n)))):
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      {==}

# What the edit finds for a def
# -----------------------------

def some_or(m: Maybe<&2, Sl.Hint>) -> Sl.Hint:
  match m:
    case Some{h}:
      h
    case None{}:
      Sl.Hint.cut{Nil{}}

# x, y: the first misnamed one of the def before the change, and after it
def found(m: Maybe<&2, E.Known>, +n: Name(), +x: Bad(), +y: Bad(), h: Keep<n, x, y>, +k: Name(), g: Good(m, V.Hint.bad(x, k), n)) -> {E.Def.hint(False{}, m, u => V.Hint.bad(y, k)) == V.Hint.bad(y, k) : Maybe<&2, Sl.Hint>}:
  match m h g:
    case Some{E.Known.look{}} _ _:
      {==}
    case None{} Keep.gone{+mm, ex, _} g:
      Empty.absurd({m == V.Hint.bad(y, k) : Maybe<&2, Sl.Hint>}, {\{V.Misnamed: +w2977 => +w2978 => e3 => K.ft(Empty, Equal.cong(Maybe<&2, Sl.Hint>, Bool, x3 => Maybe.is_some(&2, Sl.Hint, x3), V.Hint.bad(Some{V.Misnamed{w2977, w2978}}, k), None{}, e3)); \{}} : @m3: V.Misnamed -> @e3: {V.Hint.bad(Some{m3}, k) == None{} : Maybe<&2, Sl.Hint>} -> Empty}(mm, (%ex : {V.Hint.bad(_, k) == m : Maybe<&2, Sl.Hint>}; g)))
    case None{} Keep.same{e} g:
      %e : {m == V.Hint.bad(_, k) : Maybe<&2, Sl.Hint>}
      Equal.sym(Maybe<&2, Sl.Hint>, V.Hint.bad(x, k), m, g)
    case Some{E.Known.stays{+h0}} Keep.gone{+mm, ex, e} Sp.And{eh, ne}:
      H.true_not({Some{h0} == V.Hint.bad(y, k) : Maybe<&2, Sl.Hint>}, Sd.Name.is_eq(N.Misnamed.k(mm), n), e,
        (%Equal.sym(Name(), N.Misnamed.k(mm), Hint.k(h0), {\{V.Misnamed: \{True: +j => e2 => Equal.cong(Maybe<&2, Sl.Hint>, Name(), x2 => Hint.k(some_or(x2)), Some{Sl.Hint.twice{Some{k}, j}}, Some{h0}, e2); \{False: +j => e2 => Equal.cong(Maybe<&2, Sl.Hint>, Name(), x2 => Hint.k(some_or(x2)), Some{Sl.Hint.missing{Some{k}, j}}, Some{h0}, e2); \{}}}; \{}} : @+m2: V.Misnamed -> @e2: {V.Hint.bad(Some{m2}, k) == Some{h0} : Maybe<&2, Sl.Hint>} -> {N.Misnamed.k(m2) == Hint.k(h0) : Name()}}(mm, (%ex : {V.Hint.bad(_, k) == Some{h0} : Maybe<&2, Sl.Hint>}; eh))) : Not(Sd.Name.is_eq(_, n)); ne))
    case Some{E.Known.stays{+h0}} Keep.same{e} Sp.And{eh, _}:
      %e : {Some{h0} == V.Hint.bad(_, k) : Maybe<&2, Sl.Hint>}
      Equal.sym(Maybe<&2, Sl.Hint>, V.Hint.bad(x, k), Some{h0}, eh)

def Right(d: Bk.Def, +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks()) -> Data:
  match d:
    case Bk.Def{+k, +T, +v, _}:
      {E.Def.hint(Y.Marks.has(k, gone), Know(k, t), u => V.Hint.bad(Mis(T, v, s), k)) == V.Hint.bad(Mis(T, v, s), k) : Maybe<&2, Sl.Hint>}

def Rights(ds: Defs(), +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks()) -> Data:
  Sp.Every(Bk.Def, ds, d => Right(d, gone, t, s))

def again_is(ds: Defs(), +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks(), h: Rights(ds, gone, t, s)) -> {E.Hints.again(ds, gone, t, s) == Bads(ds, s) : Hints()}:
  match ds h:
    case Nil{} _:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +r} Sp.And{a, b}:
      %Equal.sym(Maybe<&2, Sl.Hint>, E.Def.hint(Y.Marks.has(k, gone), Know(k, t), u => V.Hint.bad(Mis(T, v, s), k)), V.Hint.bad(Mis(T, v, s), k), a) : {V.Hint.cons(_, E.Hints.again(r, gone, t, s)) == V.Hint.cons(V.Hint.bad(Mis(T, v, s), k), Bads(r, s)) : Hints()}
      Equal.cong(Hints(), Hints(), x => V.Hint.cons(V.Hint.bad(Mis(T, v, s), k), x), E.Hints.again(r, gone, t, s), Bads(r, s), again_is(r, gone, t, s, b))

# What the hints before the change say of a def that has not the changed name
def good(+i: D.Instance, +c: Sl.Change, +a: Defs(), +k: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: Defs(), +ea: {Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}) == Sl.Instance.book(i) : Defs()}, +ne: Not(Sd.Name.is_eq(Sl.Change.name(c), k))) ->
  Good(Know(k, E.Hints.known(Bads(Sl.Instance.book(i), A(i)), Sl.Change.name(c), B(i, c))), V.Hint.bad(Mis(T, v, A(i)), k), Sl.Change.name(c)):
  +n = Sl.Change.name(c)
  %ea : Good(Know(k, E.Hints.known(Bads(_, A(i)), n, B(i, c))), V.Hint.bad(Mis(T, v, A(i)), k), n)
  By.bool.of(E.Mark.is_twice(At(k, B(i, c))), t => @hb: Is(Bool.or(t, Bool.not(Nat.is_gt(Count(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), k), 1n)))) -> Good(Know(k, E.Hints.known(Bads(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), A(i)), n, B(i, c))), V.Hint.bad(Mis(T, v, A(i)), k), n), +et => hb => back(a, Con{Bk.Def{k, T, v, o}, r}, k, A(i), n, B(i, c), V.Hint.bad(Mis(T, v, A(i)), k), alone_yes(a, k, B(i, c), et), own_step(Mis(T, v, A(i)), k, Bads(r, A(i)), n, B(i, c), quiet(r, k, A(i), n, B(i, c), alone_yes(r, k, B(i, c), et)))), +et => hb => (+all = Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}); +h = By.bool(Nat.is_gt(Count(all, k), 1n), b => @h3: Is(Bool.not(b)) -> Not(b), h3 => K.ff(Not(True{}), h3), h3 => {==})(hb); +e1 = {(%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Sl.Defs.count.if(_, Count(r, k)) == 1n+Count(r, k) : Nat}; {==}) : {Count(Con{Bk.Def{k, T, v, o}, r}, k) == 1n+Count(r, k) : Nat}}; +z = By.nat(Count(r, k), c2 => @h2: Not(Nat.is_gt(1n+c2, 1n)) -> {c2 == 0n : Nat}, h2 => {==}, p => h2 => K.ft({1n+p == 0n : Nat}, h2))(By.bool.of(Nat.is_gt(1n+Count(r, k), 1n), b2 => Not(b2), eb => H.true_not(Not(True{}), Nat.is_gt(Count(Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), k), 1n), back_gt(a, Con{Bk.Def{k, T, v, o}, r}, k, (%Equal.sym(Nat, Count(Con{Bk.Def{k, T, v, o}, r}, k), 1n+Count(r, k), e1) : Is(Nat.is_gt(_, 1n)); eb)), h), eb => {==})); back(a, Con{Bk.Def{k, T, v, o}, r}, k, A(i), n, B(i, c), V.Hint.bad(Mis(T, v, A(i)), k), alone_back(a, Con{Bk.Def{k, T, v, o}, r}, k, B(i, c), Count(r, k), e1, h), own_step(Mis(T, v, A(i)), k, Bads(r, A(i)), n, B(i, c), quiet(r, k, A(i), n, B(i, c), alone_none(r, k, B(i, c), z))))))((%Equal.sym(Defs(), Eu.Back(a, Con{Bk.Def{k, T, v, o}, r}), Sl.Instance.book(i), ea) : Is(Bool.or(E.Mark.is_twice(At(k, B(i, c))), Bool.not(Nat.is_gt(Count(_, k), 1n)))) %count_same(i, c, k, ne) : Is(Bool.or(E.Mark.is_twice(At(k, B(i, c))), Bool.not(Nat.is_gt(_, 1n)))) %Equal.sym(Maybe<&2, Bool>, At(k, B(i, c)), H.Counted(Count(Next(i, c), k)), H.counted(Next(i, c), k)) : Is(Bool.or(E.Mark.is_twice(_), Bool.not(Nat.is_gt(Count(Next(i, c), k), 1n)))) twice_or(Count(Next(i, c), k))))

def Look(+n: Name(), t: Nm.Trie<E.Known>) -> Nm.Trie<E.Known>:
  Nm.Trie.set(E.Known, n, Some{E.Known.look{}}, t)

# what the hints before the change say
def Said(+i: D.Instance, +c: Sl.Change) -> Nm.Trie<E.Known>:
  E.Hints.known(Bads(Sl.Instance.book(i), A(i)), Sl.Change.name(c), B(i, c))

def look_own(+k: Name(), +n: Name(), +t: Nm.Trie<E.Known>, -h: Maybe<&2, Sl.Hint>, e: Is(Sd.Name.is_eq(k, n))) -> {E.Def.hint(False{}, Know(k, Look(n, t)), u => h) == h : Maybe<&2, Sl.Hint>}:
  %Np.name.eq(k, n, e) : {E.Def.hint(False{}, Know(k, Look(_, t)), u => h) == h : Maybe<&2, Sl.Hint>}
  %Equal.sym(Maybe<&2, E.Known>, Know(k, Look(k, t)), Some{E.Known.look{}}, Np.get.same(E.Known, k, Some{E.Known.look{}}, t)) : {E.Def.hint(False{}, _, u => h) == h : Maybe<&2, Sl.Hint>}
  {==}

def put_rights(ds: Defs(), +i: D.Instance, +c: Sl.Change, +a: Defs(), +ea: {Eu.Back(a, ds) == Sl.Instance.book(i) : Defs()}, +hn: Owns(i, c)) -> Rights(ds, Nm.Trie.empty{}, Look(Sl.Change.name(c), Said(i, c)), B(i, c)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r}:
      Sp.And{By.bool.of(Sd.Name.is_eq(k, Sl.Change.name(c)), b => {E.Def.hint(False{}, Know(k, Look(Sl.Change.name(c), Said(i, c))), u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}, +eb => look_own(k, Sl.Change.name(c), Said(i, c), V.Hint.bad(Mis(T, v, B(i, c)), k), eb), +eb => (+n = Sl.Change.name(c); %Equal.sym(Maybe<&2, E.Known>, Know(k, Look(n, Said(i, c))), Know(k, Said(i, c)), Np.get.other(E.Known, k, n, Some{E.Known.look{}}, Said(i, c), eb)) : {E.Def.hint(False{}, _, u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}; found(Know(k, Said(i, c)), n, Mis(T, v, A(i)), Mis(T, v, B(i, c)), term_keep(T, i, c, V.Term.bad(v, A(i), None{}), V.Term.bad(v, B(i, c), None{}), hn, term_keep(v, i, c, None{}, None{}, hn, Keep.same{{==}})), k, good(i, c, a, k, T, v, o, r, ea, Np.name.sym(k, n, eb))))), put_rights(r, i, c, Con{Bk.Def{k, T, v, o}, a}, ea, hn)}

# what the edit knows of a name, with the ones to look at. b: whether the name is one of these
type Looked<-k: Name(), -t: Nm.Trie<E.Known>, -old: Nm.Trie<E.Known>, -b: Bool> is Data:
  Looked.yes{e: {Know(k, t) == Some{E.Known.look{}} : Maybe<&2, E.Known>}}
  Looked.no{e: {Know(k, t) == Know(k, old) : Maybe<&2, E.Known>}, eb: Not(b)}

def looked_if(b: Bool, +j: Name(), +k: Name(), +t: Nm.Trie<E.Known>, -old: Nm.Trie<E.Known>, -m: Bool, eb: {Sd.Name.is_eq(j, k) == b : Bool}, h: Looked<k, t, old, m>) -> Looked<k, Look(j, t), old, Bool.or(b, m)>:
  match b h:
    case True{} _:
      Looked.yes{(%Equal.sym(Name(), j, k, Np.name.eq(j, k, eb)) : {Know(k, Look(_, t)) == Some{E.Known.look{}} : Maybe<&2, E.Known>}; Np.get.same(E.Known, k, Some{E.Known.look{}}, t))}
    case False{} Looked.yes{e}:
      Looked.yes{Equal.trans(Maybe<&2, E.Known>, Know(k, Look(j, t)), Know(k, t), Some{E.Known.look{}}, Np.get.other(E.Known, k, j, Some{E.Known.look{}}, t, Np.name.sym(j, k, eb)), e)}
    case False{} Looked.no{e, em}:
      Looked.no{Equal.trans(Maybe<&2, E.Known>, Know(k, Look(j, t)), Know(k, t), Know(k, old), Np.get.other(E.Known, k, j, Some{E.Known.look{}}, t, Np.name.sym(j, k, eb)), e), em}

def looked(open: Names(), +k: Name(), +old: Nm.Trie<E.Known>) -> Looked<k, E.Looks.put(open, old), old, Th.Names.has(open, k)>:
  match open:
    case Nil{}:
      Looked.no{{==}, {==}}
    case Con{+j, +rest}:
      looked_if(Sd.Name.is_eq(j, k), j, k, E.Looks.put(rest, old), old, Th.Names.has(rest, k), {==}, looked(rest, k, old))

def drop_rights(ds: Defs(), +open: Names(), +w: List<&2, Bk.Term>, +i: D.Instance, +c: Sl.Change, +a: Defs(), +gone: Marks(), +ea: {Eu.Back(a, ds) == Sl.Instance.book(i) : Defs()}, +hg: Lf.In(gone, Sl.Change.name(c)), st: Eu.Stays(D.Defs.fill(ds, open, w), gone)) ->
  Rights(ds, gone, E.Looks.put(Sl.Names.drop(open, Sl.Change.name(c)), Said(i, c)), B(i, c)):
  match ds st:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, xs}:
      +n = Sl.Change.name(c)
      Sp.And{{\{True: +eg2 => _ => {==}; \{False: +eg2 => \{Looked.yes: e => (%Equal.sym(Maybe<&2, E.Known>, Know(k, E.Looks.put(Sl.Names.drop(open, n), Said(i, c))), Some{E.Known.look{}}, e) : {E.Def.hint(False{}, _, u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}; {==}); \{Looked.no: e => eb2 => (%Equal.sym(Maybe<&2, E.Known>, Know(k, E.Looks.put(Sl.Names.drop(open, n), Said(i, c))), Know(k, Said(i, c)), e) : {E.Def.hint(False{}, _, u => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}; +n2 = Sl.Change.name(c); +hc = {\{Lf.Stay.in: q => q; \{Lf.Stay.out: e2 => H.true_not(Not(E.Def.hits(k, T, v, gone)), Y.Marks.has(k, gone), e2, eg2); \{}}} : @st2: Lf.Stay<gone, Bk.Def{k, T, v, o}, Lf.Clean(gone, Bk.Def{k, T, v, o})> -> Not(E.Def.hits(k, T, v, gone))}((%H.body_closed(open, w, k, v, By.bool.of(Th.Names.has(open, k), b => {b == False{} : Bool}, eb => H.true_not({True{} == False{} : Bool}, Th.Names.has(Sl.Names.drop(open, n), k), To.drop_has(open, n, k, Np.name.sym(n, k, not_gone(Sd.Name.is_eq(n, k), k, n, gone, hg, eg2, {==})), eb), eb2), eb => {==})) : Lf.Stay<gone, Bk.Def{k, T, _, o}, Lf.Clean(gone, Bk.Def{k, T, _, o})>; x)); +hv = H.or_no_r(Y.Marks.has(k, gone), Bool.or(E.Term.hits(T, gone), E.Term.hits(v, gone)), hc); found(Know(k, Said(i, c)), n2, Mis(T, v, A(i)), Mis(T, v, B(i, c)), Keep.same{term_same(T, i, c, gone, V.Term.bad(v, A(i), None{}), V.Term.bad(v, B(i, c), None{}), hg, H.or_no_l(E.Term.hits(T, gone), E.Term.hits(v, gone), hv), term_same(v, i, c, gone, None{}, None{}, hg, H.or_no_r(E.Term.hits(T, gone), E.Term.hits(v, gone), hv), {==}))}, k, good(i, c, a, k, T, v, o, r, ea, not_gone(Sd.Name.is_eq(n2, k), k, n2, gone, hg, eg2, {==})))); \{}}}; \{}}} : @g2: Bool -> @+eg2: {Y.Marks.has(k, gone) == g2 : Bool} -> @l2: Looked<k, E.Looks.put(Sl.Names.drop(open, n), Said(i, c)), Said(i, c), Th.Names.has(Sl.Names.drop(open, n), k)> -> {E.Def.hint(g2, Know(k, E.Looks.put(Sl.Names.drop(open, n), Said(i, c))), u2 => V.Hint.bad(Mis(T, v, B(i, c)), k)) == V.Hint.bad(Mis(T, v, B(i, c)), k) : Maybe<&2, Sl.Hint>}}(Y.Marks.has(k, gone), {==}, looked(Sl.Names.drop(open, n), k, Said(i, c))),
        drop_rights(r, open, w, i, c, Con{Bk.Def{k, T, v, o}, a}, gone, ea, hg, xs)}

def swap_all(ds: Defs(), +d: Bk.Def, +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.swap(ds, d), gone, t, s):
  match ds:
    case Nil{}:
      Sp.And{hd, Unit{}}
    case Con{+old, +r}:
      {\{True: \{Sp.And: _ => y2 => Sp.And{hd, y2}; \{}}; \{False: \{Sp.And: x2 => y2 => Sp.And{x2, swap_all(r, d, gone, t, s, hd, y2)}; \{}}; \{}}} : @b2: Bool -> @hs2: Rights(Con{old, r}, gone, t, s) -> Rights(Sl.Defs.put.if(b2, d, old, u => Sl.Defs.swap(r, d), r), gone, t, s)}(Sd.Name.is_eq(Sl.Def.name(old), Sl.Def.name(d)), hs)

def add_all(ds: Defs(), +d: Bk.Def, +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.add(ds, d), gone, t, s):
  match ds hs:
    case Nil{} _:
      Sp.And{hd, Unit{}}
    case Con{_, +r} Sp.And{x, y}:
      Sp.And{x, add_all(r, d, gone, t, s, hd, y)}

def put_all(b: Bool, +ds: Defs(), +d: Bk.Def, +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.put.at(b, ds, d), gone, t, s):
  match b:
    case True{}:
      add_all(ds, d, gone, t, s, hd, hs)
    case False{}:
      swap_all(ds, d, gone, t, s, hd, hs)

def before_all(ds: Defs(), +d: Bk.Def, +at: Name(), +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks(), hd: Right(d, gone, t, s), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.before(ds, d, at), gone, t, s):
  match ds:
    case Nil{}:
      Sp.And{hd, Unit{}}
    case Con{+old, +r}:
      {\{True: hs2 => Sp.And{hd, hs2}; \{False: \{Sp.And: x2 => y2 => Sp.And{x2, before_all(r, d, at, gone, t, s, hd, y2)}; \{}}; \{}}} : @b2: Bool -> @hs3: Rights(Con{old, r}, gone, t, s) -> Rights(Sl.Defs.before.if(b2, d, old, u => Sl.Defs.before(r, d, at), r), gone, t, s)}(Sd.Name.is_eq(L.Def.name(old), at), hs)

def less_all(ds: Defs(), +ks: Names(), +gone: Marks(), +t: Nm.Trie<E.Known>, +s: Marks(), hs: Rights(ds, gone, t, s)) -> Rights(Sl.Defs.drop(ds, ks), gone, t, s):
  match ds hs:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +r} Sp.And{x, +y}:
      By.bool(Th.Names.has(ks, k), b => Rights(Sl.Defs.drop.if(b, Bk.Def{k, T, v, o}, Sl.Defs.drop(r, ks)), gone, t, s), less_all(r, ks, gone, t, s, y), Sp.And{x, less_all(r, ks, gone, t, s, y)})

# The names after the change
# --------------------------

# the names that the edit gives are the ones of the new book
def names_same(m: Maybe<&2, Bool>, +ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, em: {Nm.Trie.get(Bool, n, H.Known(ds)) == m : Maybe<&2, Bool>}) ->
  {E.Names.same.if(m, H.Known(ds), u => H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o}))) == H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}:
  match m:
    case Some{False{}}:
      +em2 = em
      %Equal.sym(Bool, Nat.is_gt(Sl.Defs.count(ds, n), 1n), False{}, Oe.once_of(ds, n, em2)) : {H.Known(ds) == H.Known(Sl.Defs.put.at(_, ds, Bk.Def{n, T, v, o})) : Nm.Trie<Bool>}
      %Equal.sym(Names(), Sl.Defs.names(Sl.Defs.swap(ds, Bk.Def{n, T, v, o})), Sl.Defs.names(ds),
        Oe.swap_names(ds, n, T, v, o, Oe.there_of(ds, n, em2))) : {H.Known(ds) == V.Names.of(_) : Nm.Trie<Bool>}
      {==}
    case Some{True{}}:
      {==}
    case None{}:
      {==}

# A def that the book has, and that is to go before another one
def there_put(c: Nat, +b: Bool, +ds: Defs(), +d: Bk.Def, +at: Name(), h: {H.Counted(c) == Some{b} : Maybe<&2, Bool>}) -> {Sl.Defs.put(ds, d) == Sl.Defs.insert(c, ds, d, at) : Defs()}:
  match c:
    case 0n:
      K.ff({Sl.Defs.put(ds, d) == Sl.Defs.before(ds, d, at) : Defs()}, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), None{}, Some{b}, h))
    case 1n+_:
      {==}

# The hints
# ---------

def none_some(-b: Bool, h: {None{} == Some{b} : Maybe<&2, Bool>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m => Maybe.is_some(&2, Bool, m), None{}, Some{b}, h))

def once_twice(h: {Some{False{}} == Some{True{}} : Maybe<&2, Bool>}) -> Empty:
  K.ff(Empty, Equal.cong(Maybe<&2, Bool>, Bool, m => E.Mark.is_twice(m), Some{False{}}, Some{True{}}, h))

def own_put_if(m: Maybe<&2, Bool>, +ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +em: {At(n, H.Known(ds)) == m : Maybe<&2, Bool>}, no: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty) -> Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})))>:
  match m:
    case None{}:
      Own.new{em}
    case Some{False{}}:
      Own.same{(%names_same(m, ds, n, T, v, o, em) : {At(n, H.Known(ds)) == At(n, _) : Maybe<&2, Bool>}; {==})}
    case Some{True{}}:
      Empty.absurd(Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})))>, no({==}))

def own_before(m: Maybe<&2, Bool>, +ds: Defs(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +em: {At(n, H.Known(ds)) == m : Maybe<&2, Bool>}, no: {m == Some{True{}} : Maybe<&2, Bool>} -> Empty) ->
  Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at)))>:
  match m:
    case None{}:
      Own.new{em}
    case Some{+b}:
      %there_put(Sl.Defs.count(ds, n), b, ds, Bk.Def{n, T, v, o}, at, (%H.counted(ds, n) : {_ == m : Maybe<&2, Bool>}; em)) : Own<At(n, H.Known(ds)), At(n, H.Known(_))>
      own_put_if(m, ds, n, T, v, o, em, no)

def new_right(+n: Name(), +T: Bk.Term, +v: Bk.Term, -o: Bool, +t: Nm.Trie<E.Known>, +s: Marks()) -> Right(Bk.Def{n, T, v, o}, Nm.Trie.empty{}, Look(n, t), s):
  look_own(n, n, t, V.Hint.bad(Mis(T, v, s), n), Np.name.refl(n))

def Now(i: D.Instance, +c: Sl.Change) -> Data:
  {E.Hints.again(Next(i, c), Nm.Trie.empty{}, Look(Sl.Change.name(c), Said(i, c)), B(i, c)) == Bads(Next(i, c), B(i, c)) : Hints()}

def put_ok(+ds: Defs(), +open: Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +is_open: Bool, +hn: Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.put(ds, Bk.Def{n, T, v, o})))>) -> Now(D.Instance{ds, open}, Sl.Change.put{Bk.Def{n, T, v, o}, is_open}):
  +i : D.Instance = D.Instance{ds, open}
  +c : Sl.Change = Sl.Change.put{Bk.Def{n, T, v, o}, is_open}
  again_is(Next(i, c), Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c),
    put_all(Nat.is_gt(Sl.Defs.count(ds, n), 1n), ds, Bk.Def{n, T, v, o}, Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c), new_right(n, T, v, o, Said(i, c), B(i, c)), put_rights(ds, i, c, Nil{}, {==}, hn)))

def before_ok(+ds: Defs(), +open: Names(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +at: Name(), +is_open: Bool, +hn: Own<At(n, H.Known(ds)), At(n, H.Known(Sl.Defs.insert(Sl.Defs.count(ds, n), ds, Bk.Def{n, T, v, o}, at)))>) -> Now(D.Instance{ds, open}, Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}):
  +i : D.Instance = D.Instance{ds, open}
  +c : Sl.Change = Sl.Change.before{Bk.Def{n, T, v, o}, at, is_open}
  again_is(Next(i, c), Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c),
    By.nat(Sl.Defs.count(ds, n), there => Rights(Sl.Defs.insert(there, ds, Bk.Def{n, T, v, o}, at), Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c)), before_all(ds, Bk.Def{n, T, v, o}, at, Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c), new_right(n, T, v, o, Said(i, c), B(i, c)), put_rights(ds, i, c, Nil{}, {==}, hn)), _ => put_all(Nat.is_gt(Sl.Defs.count(ds, Sl.Def.name(Bk.Def{n, T, v, o})), 1n), ds, Bk.Def{n, T, v, o}, Nm.Trie.empty{}, Look(n, Said(i, c)), B(i, c), new_right(n, T, v, o, Said(i, c), B(i, c)), put_rights(ds, i, c, Nil{}, {==}, hn))))

def hints_if(m: Maybe<&2, Bool>, i: D.Instance, c: Sl.Change, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +em: {At(Sl.Change.name(c), A(i)) == m : Maybe<&2, Bool>}) ->
  {E.Hints.change(m, c, Bads(Sl.Instance.book(i), A(i)), u => Sh.Shelf.gone(x, Sl.Change.name(c)), B(i, c), Sl.Instance.change(i, c)) == Bads(Next(i, c), B(i, c)) : Hints()}:
  match m i c:
    case Some{True{}} _ _:
      {==}
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.drop{+n}:
      By.maybe.of(Marks(), Sh.Shelf.gone(x, n), m2 => {E.Hints.less(m2, n, Bads(ds, H.Known(ds)), B(D.Instance{ds, open}, Sl.Change.drop{n}), D.Instance{Sl.Defs.drop(ds, [n]), Sl.Names.drop(open, n)}) == Bads(Sl.Defs.drop(ds, [n]), B(D.Instance{ds, open}, Sl.Change.drop{n})) : Hints()}, +em2 => {==}, +g => +em2 => (+i2 : D.Instance = D.Instance{ds, open}; +c2 : Sl.Change = Sl.Change.drop{n}; +wk = Eu.walk(x, n, g, em2); +t = E.Looks.put(Sl.Names.drop(open, n), Said(i2, c2)); again_is(Sl.Defs.drop(ds, [n]), g, t, B(i2, c2), less_all(ds, [n], g, t, B(i2, c2), drop_rights(ds, open, w, i2, c2, Nil{}, g, {==}, Eu.gone_n(x, n, g, wk, Eu.Rf(x), {==}), Eu.stays_all(x, D.Defs.fill(ds, open, w), ex, n, g, wk))))))
    case None{} D.Instance{+ds, _} Sl.Change.drop{+n}:
      %Equal.sym(Defs(), Sl.Defs.drop(ds, [n]), ds, Es.less_none(ds, n, Es.none_zero(Sl.Defs.count(ds, n), (%H.counted(ds, n) : {_ == m : Maybe<&2, Bool>}; em)))) : {Bads(ds, H.Known(ds)) == Bads(_, H.Known(_)) : Hints()}
      {==}
    case None{} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      put_ok(ds, open, n, T, v, o, is_open, own_put_if(m, ds, n, T, v, o, em, h => none_some(True{}, h)))
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.put{Bk.Def{+n, +T, +v, +o}, +is_open}:
      put_ok(ds, open, n, T, v, o, is_open, own_put_if(m, ds, n, T, v, o, em, h => once_twice(h)))
    case None{} D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open}:
      before_ok(ds, open, n, T, v, o, at, is_open, own_before(m, ds, n, T, v, o, at, em, h => none_some(True{}, h)))
    case Some{False{}} D.Instance{+ds, +open} Sl.Change.before{Bk.Def{+n, +T, +v, +o}, +at, +is_open}:
      before_ok(ds, open, n, T, v, o, at, is_open, own_before(m, ds, n, T, v, o, at, em, h => once_twice(h)))

# names, bad: before the change. x: a shelf with a world of the instance before the change
def hints_ok(+i: D.Instance, +c: Sl.Change, +bad: Hints(), +names: Marks(), +names2: Marks(), +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +en: {names == A(i) : Marks()}, eb: {bad == Bads(Sl.Instance.book(i), names) : Hints()}, e2: {names2 == B(i, c) : Marks()}) ->
  {E.Hints.change(At(Sl.Change.name(c), names), c, bad, u => Sh.Shelf.gone(x, Sl.Change.name(c)), names2, Sl.Instance.change(i, c)) == Bads(Next(i, c), names2) : Hints()}:
  %Equal.sym(Hints(), bad, Bads(Sl.Instance.book(i), names), eb) : {E.Hints.change(At(Sl.Change.name(c), names), c, _, u => Sh.Shelf.gone(x, Sl.Change.name(c)), names2, Sl.Instance.change(i, c)) == Bads(Next(i, c), names2) : Hints()}
  %Equal.sym(Marks(), names, A(i), en) : {E.Hints.change(At(Sl.Change.name(c), _), c, Bads(Sl.Instance.book(i), _), u => Sh.Shelf.gone(x, Sl.Change.name(c)), names2, Sl.Instance.change(i, c)) == Bads(Next(i, c), names2) : Hints()}
  %Equal.sym(Marks(), names2, B(i, c), e2) : {E.Hints.change(At(Sl.Change.name(c), A(i)), c, Bads(Sl.Instance.book(i), A(i)), u => Sh.Shelf.gone(x, Sl.Change.name(c)), _, Sl.Instance.change(i, c)) == Bads(Next(i, c), _) : Hints()}
  hints_if(At(Sl.Change.name(c), A(i)), i, c, w, x, ex, {==})
