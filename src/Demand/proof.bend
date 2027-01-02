import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Book/Same/impl.bend as Sm
import ../Book/Same/proof.bend as Smp
import ../Compiler/Names/impl.bend as Nm
import ../Compiler/Names/proof.bend as Np
import ../Shared/proofs/numop.bend as No
import ../Incremental/Engine/impl.bend as En
import ../Incremental/Engine/proofs/same.bend as Ism
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/reach.bend as R
import ../Front/Load/impl.bend as L
import ../Front/Load/spec.bend as Fs
import ../Front/Load/proofs.bend as Lp
import ../solver_contract/spec.bend as Contract
import ../Solver/spec.bend as D
import ../Solver/Core/solver_laws.bend as Sl
import ../Solver/Core/solver.bend as V
import ../Solver/Core/solver_spec.bend as Ssp
import ../Solver/Core/search.bend as F
import ../Solver/Core/search_book.bend as B
import ../Solver/Core/propose.bend as Pr
import ../Solver/Core/proofs/solver_meets.bend as Me
import ../Solver/Core/proofs/solver_edit.bend as Ed
import ../Solver/Core/proofs/solver_work.bend as Wk
import ../Solver/Core/proofs/hint_law.bend as Hi
import ./graph.bend as G
import ./impl.bend as Dm
import ./spec.bend as Sp
import ../Shared/proofs/split.bend as By
import ../Shared/proofs/kit.bend as K
import ../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te
import ../Solver/Core/proofs/terms.bend as Te2

# Proofs of src/Demand/spec.bend
# ==============================

# Basic Bool / Maybe helpers
# --------------------------

def and.same(+old_ds: List<&2, Bk.Def>, new_ds: List<&2, Bk.Def>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds)))

# Proof of why_path_is_valid
# --------------------------

# reversed path ending at start: head is current node, each step goes backwards along an edge in adj
def Rev.Valid(p: List<&2, U32>, +adj: G.Adj(), +start: U32) -> Bool:
  match p:
    case Nil{}:
      False{}
    case Con{+u, Nil{}}:
      U32.is_eq(u, start)
    case Con{+u, Con{+w, r}}:
      Bool.and(Sp.Spec.has_edge(adj, w, u), Rev.Valid(Con{w, r}, adj, start))

def All.Rev(ps: List<&2, List<&2, U32>>, +adj: G.Adj(), +start: U32) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{p, r}:
      Bool.and(Rev.Valid(p, adj, start), All.Rev(r, adj, start))

def All.Has(vs: List<&2, U32>, +xs: List<&2, U32>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case Con{v, r}:
      Bool.and(Sd.U32s.has(xs, v), All.Has(r, xs))

def all_has_cons(vs: List<&2, U32>, +x: U32, +xs: List<&2, U32>, +h: K.Yes(All.Has(vs, xs))) -> K.Yes(All.Has(vs, Con{x, xs})):
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      +hv = K.and.l(Sd.U32s.has(xs, v), All.Has(r, xs), h)
      +hr = K.and.r(Sd.U32s.has(xs, v), All.Has(r, xs), h)
      K.and.i(Sd.U32s.has(Con{x, xs}, v), All.Has(r, Con{x, xs}), By.bool(U32.is_eq(x, v), a => K.Yes(Bool.or(a, Sd.U32s.has(xs, v))), {==}, hv), all_has_cons(r, x, xs, hr))

def all_has_refl(xs: List<&2, U32>) -> K.Yes(All.Has(xs, xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      K.and.i(Sd.U32s.has(xs, x), All.Has(r, xs), Bo.or.l(U32.is_eq(x, x), Sd.U32s.has(r, x), No.eq.same(x)), all_has_cons(r, x, r, all_has_refl(r)))

def all_rev_go(
  xs: List<&2, List<&2, U32>>,
  +acc: List<&2, List<&2, U32>>,
  +adj: G.Adj(),
  +start: U32,
  +hxs: K.Yes(All.Rev(xs, adj, start)),
  hacc: K.Yes(All.Rev(acc, adj, start))
) -> K.Yes(All.Rev(List.reverse.go(&2, List<&2, U32>, xs, acc), adj, start)):
  match xs:
    case Nil{}:
      hacc
    case Con{+p, +r}:
      +t1 = Rev.Valid(p, adj, start)
      +hp = K.and.l(t1, All.Rev(r, adj, start), hxs)
      +hr = K.and.r(t1, All.Rev(r, adj, start), hxs)
      all_rev_go(r, Con{p, acc}, adj, start, hr, K.and.i(t1, All.Rev(acc, adj, start), hp, hacc))

def rev_go_valid(
  rest: List<&2, U32>,
  +u: U32,
  +acc: List<&2, U32>,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +hr: K.Yes(Rev.Valid(Con{u, rest}, adj, start)),
  hw: K.Yes(Sp.Walk.Valid(acc, adj, u, goal))
) -> K.Yes(Sp.Path.Valid(adj, start, goal, List.reverse.go(&2, U32, rest, Con{u, acc}))):
  match rest:
    case Nil{}:
      K.and.i(U32.is_eq(u, start), Sp.Walk.Valid(acc, adj, u, goal), hr, hw)
    case Con{+w, +more}:
      +t1 = Sp.Spec.has_edge(adj, w, u)
      +he = K.and.l(t1, Rev.Valid(rest, adj, start), hr)
      +hm = K.and.r(t1, Rev.Valid(rest, adj, start), hr)
      +hw1 = K.and.i(t1, Sp.Walk.Valid(acc, adj, u, goal), he, hw)
      rev_go_valid(more, w, Con{u, acc}, adj, start, goal, hm, hw1)

def Enq.back(e: G.Enq) -> List<&2, List<&2, U32>>:
  match e:
    case G.Enq{_, b}:
      b

def enq_all_valid(
  vs: List<&2, U32>,
  +u: U32,
  +rest: List<&2, U32>,
  e: G.Enq,
  +adj: G.Adj(),
  +start: U32,
  +hvs: K.Yes(All.Has(vs, G.Adj.get(adj, u))),
  +hp: K.Yes(Rev.Valid(Con{u, rest}, adj, start)),
  +hb: K.Yes(All.Rev(Enq.back(e), adj, start))
) -> K.Yes(All.Rev(Enq.back(G.Enq.all(vs, Con{u, rest}, e)), adj, start)):
  match vs e:
    case Nil{} _:
      hb
    case Con{+v, +more} G.Enq{+seen, +back}:
      +t1 = G.Adj.get(adj, u)
      +hv = K.and.l(Sd.U32s.has(t1, v), All.Has(more, t1), hvs)
      +hm = K.and.r(Sd.U32s.has(t1, v), All.Has(more, t1), hvs)
      enq_all_valid(more, u, rest, G.Enq.step(G.Tab.has(seen, v), v, Con{u, rest}, seen, back), adj, start, hm, hp,
        By.bool(G.Tab.has(seen, v), met => K.Yes(All.Rev(Enq.back(G.Enq.step(met, v, Con{u, rest}, seen, back)), adj, start)), hb, (+hp1 = K.and.i(Sp.Spec.has_edge(adj, u, v), Rev.Valid(Con{u, rest}, adj, start), hv, hp); K.and.i(Rev.Valid(Con{v, Con{u, rest}}, adj, start), All.Rev(back, adj, start), hp1, hb))))

def bfs_of_enq(
  e: G.Enq,
  +p: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +more: List<&2, List<&2, U32>>,
  +path: List<&2, U32>,
  hm: K.Yes(All.Rev(more, adj, start)),
  hb: K.Yes(All.Rev(Enq.back(e), adj, start)),
  ih: @s: T.Tab<Bool> -> @f: List<&2, List<&2, U32>> -> @b: List<&2, List<&2, U32>> ->
    K.Yes(All.Rev(f, adj, start)) -> K.Yes(All.Rev(b, adj, start)) ->
    {G.Path.bfs.go(p, adj, goal, s, f, b) == Some{path} : Maybe<&2, List<&2, U32>>} ->
    K.Yes(Sp.Path.Valid(adj, start, goal, path)),
  hres: {G.Path.bfs.step(G.BfsStep.of_enq(e, more), s => f => b => G.Path.bfs.go(p, adj, goal, s, f, b)) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> K.Yes(Sp.Path.Valid(adj, start, goal, path)):
  match e:
    case G.Enq{s1, b1}:
      ih(s1, more, b1, hm, hb, hres)

def bfs_valid(
  fuel: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +seen: T.Tab<Bool>,
  front: List<&2, List<&2, U32>>,
  back: List<&2, List<&2, U32>>,
  +path: List<&2, U32>,
  +hf: K.Yes(All.Rev(front, adj, start)),
  +hb: K.Yes(All.Rev(back, adj, start)),
  hres: {G.Path.bfs.go(fuel, adj, goal, seen, front, back) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> K.Yes(Sp.Path.Valid(adj, start, goal, path)):
  match fuel front back:
    case 0n _ _:
      K.none.some(List<&2, U32>, K.Yes(Sp.Path.Valid(adj, start, goal, path)), path, hres)
    case 1n++_ Nil{} Nil{}:
      K.none.some(List<&2, U32>, K.Yes(Sp.Path.Valid(adj, start, goal, path)), path, hres)
    case 1n++p Nil{} Con{+b, +bs}:
      bfs_valid(p, adj, start, goal, seen, List.reverse(&2, List<&2, U32>, Con{b, bs}), Nil{}, path,
        all_rev_go(Con{b, bs}, Nil{}, adj, start, hb, {==}), {==}, hres)
    case 1n++p Con{Nil{}, +more} +bk:
      +hm = K.and.r(False{}, All.Rev(more, adj, start), hf)
      bfs_valid(p, adj, start, goal, seen, more, bk, path, hm, hb, hres)
    case 1n++p Con{Con{+u, +rest}, +more} +bk:
      +hp = K.and.l(Rev.Valid(Con{u, rest}, adj, start), All.Rev(more, adj, start), hf)
      +hm = K.and.r(Rev.Valid(Con{u, rest}, adj, start), All.Rev(more, adj, start), hf)
      By.bool(U32.is_eq(u, goal), hit => @+ehit: {hit == U32.is_eq(u, goal) : Bool} -> @hres2: {G.Path.bfs.step(G.BfsStep.if(hit, adj, u, rest, seen, more, bk), s => f => b => G.Path.bfs.go(p, adj, goal, s, f, b)) == Some{path} : Maybe<&2, List<&2, U32>>} -> K.Yes(Sp.Path.Valid(adj, start, goal, path)), +ehit => hres2 => (+ep = K.some.inj(List<&2, U32>, List.reverse(&2, U32, Con{u, rest}), path, hres2); %ep : K.Yes(Sp.Path.Valid(adj, start, goal, _)); rev_go_valid(rest, u, Nil{}, adj, start, goal, hp, Equal.sym(Bool, True{}, U32.is_eq(u, goal), ehit))), ehit => hres2 => (+seen1 = T.Tab.put(Bool, seen, u, True{}); +e1 = G.Enq.all(G.Adj.get(adj, u), Con{u, rest}, G.Enq{seen1, bk}); +hb1 = enq_all_valid(G.Adj.get(adj, u), u, rest, G.Enq{seen1, bk}, adj, start, all_has_refl(G.Adj.get(adj, u)), hp, hb); bfs_of_enq(e1, p, adj, start, goal, more, path, hm, hb1, s => f => b => h1 => h2 => hr => bfs_valid(p, adj, start, goal, s, f, b, path, h1, h2, hr), hres2)))({==})(hres)

def bfs_start_valid(
  n: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +path: List<&2, U32>,
  h: {G.Path.bfs(n, adj, start, goal) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> K.Yes(Sp.Path.Valid(adj, start, goal, path)):
  +h0 = K.and.i(U32.is_eq(start, start), True{}, No.eq.same(start), {==})
  bfs_valid(n, adj, start, goal, T.Tip{}, [[start]], Nil{}, path, h0, {==}, h)

def Sp.why_path_is_valid(adj, start, goal, path, h):
  bfs_start_valid(G.Graph.fuel(), adj, start, goal, path, h)

# Proof of cost_reports_recorded_steps
# ------------------------------------

def Sp.cost_reports_recorded_steps(costs, k, given, left, h):
  +v = U32.add(Dm.Cost.get(costs, k), U32.sub(given, left))
  %Equal.sym(Bool, U32.is_ge(given, left), True{}, h) : {Dm.Cost.get(Nm.Trie.set(U32, k, Some{U32.add(Dm.Cost.get(costs, k), Bool.pick(U32, _, U32.sub(given, left), 0))}, costs), k) == v : U32}
  %Np.get.same(U32, k, Some{v}, costs) : {Maybe.default(&2, U32, Nm.Trie.get(U32, k, Nm.Trie.set(U32, k, Some{v}, costs)), 0) == Maybe.default(&2, U32, _, 0) : U32}
  {==}

# Proof of edit_advances_revision
# -------------------------------

def Sp.edit_advances_revision(meta, sk, cur, path, bs):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      ({==}, {==})

# Proofs of check_soundness and check_hints_sound
# -----------------------------------------------

def Sp.check_soundness(i, batch, implied, s, h, fuel, limits):
  Me.page_law(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, batch, implied, s, h, fuel, limits)

def Sp.check_hints_sound(i, batch, implied, s, h, fuel, limits):
  Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps)(i, batch, implied, s, h, fuel, limits)
# Proof of kept_check_equals_fresh_after_edits
# --------------------------------------------


def list_empty_nil(-A: Data, xs: List<&2, A>, h: K.Yes(List.is_empty(&2, A, xs))) -> {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      K.ff({xs == Nil{} : List<&2, A>}, h)

def count_append(a: List<&2, Bk.Def>, +b: List<&2, Bk.Def>, +k: X.Bytes) -> {Sl.Defs.count(List.append(&2, Bk.Def, a, b), k) == Nat.add(Sl.Defs.count(a, k), Sl.Defs.count(b, k)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      -t2 = Nat.add(Sl.Defs.count(r, k), Sl.Defs.count(b, k))
      +t1 = Sd.Name.is_eq(Sl.Def.name(d), k)
      %Equal.sym(Nat, Sl.Defs.count(List.append(&2, Bk.Def, r, b), k), t2, count_append(r, b, k)) :
        {Sl.Defs.count.if(t1, _) == Nat.add(Sl.Defs.count.if(t1, Sl.Defs.count(r, k)), Sl.Defs.count(b, k)) : Nat}
      By.bool(t1, b2 => {Sl.Defs.count.if(b2, t2) == Nat.add(Te2.if.count(b2, r, k), Sl.Defs.count(b, k)) : Nat}, {==}, {==})

def unique_step_hit(hit: Bool, more: Unit -> Bool, h: K.Yes(Dm.Defs.unique_step(hit, more))) -> K.No(hit):
  match hit:
    case True{}:
      K.ff(K.No(hit), h)
    case False{}:
      {==}

def unique_step_more(hit: Bool, more: Unit -> Bool, h: K.Yes(Dm.Defs.unique_step(hit, more))) -> K.Yes(more(Unit{})):
  match hit:
    case True{}:
      K.ff({more(Unit{}) == hit : Bool}, h)
    case False{}:
      h

def maybe_is_some_false(m: Maybe<&2, Unit>, h: K.No(Maybe.is_some(&2, Unit, m))) -> {m == None{} : Maybe<&2, Unit>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      K.ff({m == None{} : Maybe<&2, Unit>}, Equal.sym(Bool, True{}, False{}, h))

def unique_seen_zero(
  ds: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +k: X.Bytes,
  +h_u: K.Yes(Dm.Defs.unique_from(ds, seen)),
  +h_in: {Nm.Trie.get(Unit, k, seen) == Some{Unit{}} : Maybe<&2, Unit>}
) -> {Sl.Defs.count(ds, k) == 0n : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +t1 = Te.set.of2(j, seen)
      By.bool.of(Sd.Name.is_eq(j, k), eq => {Te2.if.count(eq, rest, k) == 0n : Nat}, eb => (+ejk = Np.name.eq(j, k, eb); +hnone = maybe_is_some_false(Nm.Trie.get(Unit, j, seen), unique_step_hit(Te.is_some.of2(j, seen), u => Dm.Defs.unique_from(rest, t1), h_u)); +hcon : {None{} == Some{Unit{}} : Maybe<&2, Unit>} = Equal.trans(Maybe<&2, Unit>, None{}, Nm.Trie.get(Unit, j, seen), Some{Unit{}}, Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, seen), None{}, hnone), (%Equal.sym(X.Bytes, j, k, ejk) : {Nm.Trie.get(Unit, _, seen) == Some{Unit{}} : Maybe<&2, Unit>}; h_in)); K.none.some(Unit, {1n+Sl.Defs.count(rest, k) == 0n : Nat}, Unit{}, hcon)), eb => (+hrest = unique_step_more(Te.is_some.of2(j, seen), u => Dm.Defs.unique_from(rest, t1), h_u); +hseen1 : {Nm.Trie.get(Unit, k, t1) == Some{Unit{}} : Maybe<&2, Unit>} = Equal.trans(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t1), Nm.Trie.get(Unit, k, seen), Some{Unit{}}, Np.get.other(Unit, k, j, Some{Unit{}}, seen, Np.name.sym(j, k, eb)), h_in); unique_seen_zero(rest, t1, k, hrest, hseen1)))

def all_in_trie(pre: List<&2, Bk.Def>, +seen: Nm.Trie<Unit>) -> Bool:
  match pre:
    case Nil{}:
      True{}
    case Con{Bk.Def{j, _, _, _}, rest}:
      Bool.and(Te.is_some.of2(j, seen), all_in_trie(rest, seen))

def all_in_trie_count_zero(
  pre: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +k: X.Bytes,
  +hall: K.Yes(all_in_trie(pre, seen)),
  +hnone: {Nm.Trie.get(Unit, k, seen) == None{} : Maybe<&2, Unit>}
) -> {Sl.Defs.count(pre, k) == 0n : Nat}:
  match pre:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +hsome = K.and.l(Te.is_some.of2(j, seen), all_in_trie(rest, seen), hall)
      +hrest = K.and.r(Te.is_some.of2(j, seen), all_in_trie(rest, seen), hall)
      By.bool.of(Sd.Name.is_eq(j, k), eq => {Te2.if.count(eq, rest, k) == 0n : Nat}, +eb => (+ejk = Np.name.eq(j, k, eb); +hnone_j : {Nm.Trie.get(Unit, j, seen) == None{} : Maybe<&2, Unit>} = (%Equal.sym(X.Bytes, j, k, ejk) : {Nm.Trie.get(Unit, _, seen) == None{} : Maybe<&2, Unit>}; hnone); +hcon : K.Yes(False{}) = (%hnone_j : K.Yes(Maybe.is_some(&2, Unit, _)); hsome); K.ff({1n+Sl.Defs.count(rest, k) == 0n : Nat}, hcon)), eb => all_in_trie_count_zero(rest, seen, k, hrest, hnone))

def all_in_trie_snoc(
  pre: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +j: X.Bytes,
  +T: Bk.Term,
  +v: Bk.Term,
  +o: Bool,
  +hall: K.Yes(all_in_trie(pre, seen))
) -> K.Yes(all_in_trie(List.append(&2, Bk.Def, pre, [Bk.Def{j, T, v, o}]), Te.set.of2(j, seen))):
  match pre:
    case Nil{}:
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Te.set.of2(j, seen)), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, seen)) :
        K.Yes(Bool.and(Maybe.is_some(&2, Unit, _), True{}))
      {==}
    case Con{Bk.Def{+x, _, _, _}, +rest}:
      -t1 = Te.set.of2(j, seen)
      -t2 = Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, x, t1))
      +hsome = K.and.l(Te.is_some.of2(x, seen), all_in_trie(rest, seen), hall)
      +hrest = K.and.r(Te.is_some.of2(x, seen), all_in_trie(rest, seen), hall)
      +h1 = By.bool.of(Sd.Name.is_eq(x, j), eq => K.Yes(t2), +eb => (+exj = Np.name.eq(x, j, eb); %Equal.sym(X.Bytes, x, j, exj) : K.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, t1))); %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, t1), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, seen)) : K.Yes(Maybe.is_some(&2, Unit, _)); {==}), eb => (%Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, x, t1), Nm.Trie.get(Unit, x, seen), Np.get.other(Unit, x, j, Some{Unit{}}, seen, eb)) : K.Yes(Maybe.is_some(&2, Unit, _)); hsome))
      +h2 = all_in_trie_snoc(rest, seen, j, T, v, o, hrest)
      %Equal.sym(Bool, t2, True{}, h1) :
        K.Yes(Bool.and(_, all_in_trie(List.append(&2, Bk.Def, rest, [Bk.Def{j, T, v, o}]), t1)))
      h2

def swap_at(
  pre: List<&2, Bk.Def>,
  +d1: Bk.Def,
  +d2: Bk.Def,
  +r1: List<&2, Bk.Def>,
  hpre: {Sl.Defs.count(pre, Sl.Def.name(d2)) == 0n : Nat},
  ename: {Sl.Def.name(d1) == Sl.Def.name(d2) : X.Bytes}
) -> {Sl.Defs.swap(Te.append.of2(pre, d1, r1), d2) == Te.append.of2(pre, d2, r1) : List<&2, Bk.Def>}:
  match pre:
    case Nil{}:
      +t1 = Sl.Def.name(d2)
      %Equal.sym(X.Bytes, Sl.Def.name(d1), t1, ename) : {Sl.Defs.put.if(Sd.Name.is_eq(_, t1), d2, d1, u => Sl.Defs.swap(r1, d2), r1) == Con{d2, r1} : List<&2, Bk.Def>}
      %Equal.sym(Bool, Sd.Name.is_eq(t1, t1), True{}, Np.name.refl(t1)) : {Sl.Defs.put.if(_, d2, d1, u => Sl.Defs.swap(r1, d2), r1) == Con{d2, r1} : List<&2, Bk.Def>}
      {==}
    case Con{+x, +xs}:
      -t2 = Te.append.of2(xs, d1, r1)
      By.bool.of(Sd.Name.is_eq(Sl.Def.name(x), Sl.Def.name(d2)), eq => @hcnt: {Sl.Defs.count.if(eq, Sl.Defs.count(xs, Sl.Def.name(d2))) == 0n : Nat} -> {Sl.Defs.put.if(eq, d2, x, u2 => Sl.Defs.swap(t2, d2), t2) == Con{x, Te.append.of2(xs, d2, r1)} : List<&2, Bk.Def>}, eb => hcnt => K.succ.zero({Con{d2, t2} == Con{x, Te.append.of2(xs, d2, r1)} : List<&2, Bk.Def>}, Sl.Defs.count(xs, Sl.Def.name(d2)), hcnt), eb => hcnt => (%swap_at(xs, d1, d2, r1, hcnt, ename) : {Con{x, Sl.Defs.swap(t2, d2)} == Con{x, _} : List<&2, Bk.Def>}; {==}))(hpre)

def apply_changes_inst(cs: List<&2, Sl.Change>, i: D.Instance) -> D.Instance:
  match cs:
    case Nil{}:
      i
    case Con{c, rest}:
      apply_changes_inst(rest, Sl.Instance.change(i, c))

def with_edit_rep(
  sk: F.Kept<B.Kept>,
  +i: D.Instance,
  +c: Sl.Change,
  r: Ssp.Kept.Represents(B.Kept, sk, i),
  -P: F.Kept<B.Kept> -> Type,
  k: @sk1: F.Kept<B.Kept> -> Ssp.Kept.Represents(B.Kept, sk1, Sl.Instance.change(i, c)) -> P(sk1)
) -> P(F.Solver.edit(~B.Kept, ~Pr.Propose.edit, sk, c)):
  match sk r:
    case F.Kept{+comp, held, _} Tuple{rc, _}:
      k(F.Solver.edit(~B.Kept, ~Pr.Propose.edit, F.Kept{comp, held, V.Stay.none{}}, c),
        Ed.edited(~B.Kept, ~Pr.Propose.edit, F.Kept{comp, None{}, V.Stay.none{}}, i, c, Tuple{rc, Ed.none_part(i)}))

def with_apply_changes(
  cs: List<&2, Sl.Change>,
  sk: F.Kept<B.Kept>,
  +i: D.Instance,
  r: Ssp.Kept.Represents(B.Kept, sk, i),
  -P: F.Kept<B.Kept> -> Type,
  k: @sk1: F.Kept<B.Kept> -> Ssp.Kept.Represents(B.Kept, sk1, apply_changes_inst(cs, i)) -> P(sk1)
) -> P(Dm.Solver.apply_changes(cs, sk)):
  match cs:
    case Nil{}:
      k(sk, r)
    case Con{+c, rest}:
      with_edit_rep(sk, i, c, r,
        sk1 => P(Dm.Solver.apply_changes(rest, sk1)),
        sk1 => r1 => with_apply_changes(rest, sk1, Sl.Instance.change(i, c), r1, P, k))

def diff_ordered_go(
  old_ds: List<&2, Bk.Def>,
  new_ds: List<&2, Bk.Def>,
  +pre: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +hps: K.Yes(all_in_trie(pre, seen)),
  +hu: K.Yes(Dm.Defs.unique_from(old_ds, seen)),
  +hseq: K.Yes(Dm.NameSeq.same(old_ds, new_ds))
) -> {apply_changes_inst(Dm.Solver.diff_ordered(old_ds, new_ds), D.Instance{List.append(&2, Bk.Def, pre, old_ds), Nil{}}) ==
      D.Instance{List.append(&2, Bk.Def, pre, new_ds), Nil{}} : D.Instance}:
  match old_ds new_ds:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({D.Instance{List.append(&2, Bk.Def, pre, Nil{}), Nil{}} == D.Instance{List.append(&2, Bk.Def, pre, new_ds), Nil{}} : D.Instance}, hseq)
    case Con{_, _} Nil{}:
      K.ff({D.Instance{List.append(&2, Bk.Def, pre, old_ds), Nil{}} == D.Instance{List.append(&2, Bk.Def, pre, Nil{}), Nil{}} : D.Instance}, hseq)
    case Con{Bk.Def{+k1, +t1, +v1, +o1}, +r1} Con{Bk.Def{+k2, +t2, +v2, +o2}, +r2}:
      +t9 = Te.set.of2(k1, seen)
      -t3 = Dm.Solver.diff_ordered(r1, r2)
      +d1 : Bk.Def = Bk.Def{k1, t1, v1, o1}
      -t6 = Te.append.of2(pre, d1, r1)
      +d2 : Bk.Def = Bk.Def{k2, t2, v2, o2}
      -t11 = Te.append.of2(pre, d2, r2)
      -t10 = List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r2)
      -t8 = Te.append.of2(pre, d2, r1)
      -t5: D.Instance = D.Instance{t11, Nil{}}
      -t4 = List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r1)
      -t12 = apply_changes_inst(t3, D.Instance{t4, Nil{}})
      +ek12 = Np.name.eq(k1, k2, K.and.l(Sd.Name.is_eq(k1, k2), Dm.NameSeq.same(r1, r2), hseq))
      +hseq_r = K.and.r(Sd.Name.is_eq(k1, k2), Dm.NameSeq.same(r1, r2), hseq)
      +hnone1 = maybe_is_some_false(Nm.Trie.get(Unit, k1, seen), unique_step_hit(Te.is_some.of2(k1, seen), u => Dm.Defs.unique_from(r1, t9), hu))
      +hu_r = unique_step_more(Te.is_some.of2(k1, seen), u => Dm.Defs.unique_from(r1, t9), hu)
      +hpre1 = all_in_trie_count_zero(pre, seen, k1, hps, hnone1)
      +hpre2 : {Sl.Defs.count(pre, k2) == 0n : Nat} = (%ek12 : {Sl.Defs.count(pre, _) == 0n : Nat}; hpre1)
      +hr1_1 = unique_seen_zero(r1, t9, k1, hu_r, Np.get.same(Unit, k1, Some{Unit{}}, seen))
      +hr1_2 : {Sl.Defs.count(r1, k2) == 0n : Nat} = (%ek12 : {Sl.Defs.count(r1, _) == 0n : Nat}; hr1_1)
      +hps1 : K.Yes(all_in_trie(List.append(&2, Bk.Def, pre, [d2]), t9)) =
        (%Equal.sym(X.Bytes, k1, k2, ek12) : K.Yes(all_in_trie(List.append(&2, Bk.Def, pre, [Bk.Def{k2, t2, v2, o2}]), Nm.Trie.set(Unit, _, Some{Unit{}}, seen)));
         all_in_trie_snoc(pre, seen, k2, t2, v2, o2, hps))
      +t7 = diff_ordered_go(r1, r2, List.append(&2, Bk.Def, pre, [d2]), t9, hps1, hu_r, hseq_r)
      By.bool.of(En.Def.same(Some{d1}, Some{d2}), same => {apply_changes_inst(Bool.pick(List<&2, Sl.Change>, same, t3, Con{Sl.Change.put{d2, False{}}, t3}), D.Instance{t6, Nil{}}) == t5 : D.Instance}, es => (+ed = K.some.inj(Bk.Def, d1, d2, Ism.defs.eq(Some{d1}, Some{d2}, es)); %Equal.sym(Bk.Def, d1, d2, ed) : {apply_changes_inst(t3, D.Instance{List.append(&2, Bk.Def, pre, Con{_, r1}), Nil{}}) == t5 : D.Instance}; %Equal.sym(List<&2, Bk.Def>, t8, t4, K.app.snoc(Bk.Def, pre, d2, r1)) : {apply_changes_inst(t3, D.Instance{_, Nil{}}) == t5 : D.Instance}; %Equal.sym(List<&2, Bk.Def>, t11, t10, K.app.snoc(Bk.Def, pre, d2, r2)) : {t12 == D.Instance{_, Nil{}} : D.Instance}; t7), es => (%Equal.sym(List<&2, Bk.Def>, Sl.Defs.put(t6, d2), t8, (+k = Sl.Def.name(d2); +hcnt : {Sl.Defs.count(t6, k) == 1n : Nat} = (%Equal.sym(Nat, Sl.Defs.count(t6, k), Nat.add(Sl.Defs.count(pre, k), Sl.Defs.count(Con{d1, r1}, k)), count_append(pre, Con{d1, r1}, k)) : {_ == 1n : Nat}; %Equal.sym(Nat, Sl.Defs.count(pre, k), 0n, hpre2) : {Nat.add(_, Sl.Defs.count(Con{d1, r1}, k)) == 1n : Nat}; %Equal.sym(X.Bytes, Sl.Def.name(d1), k, ek12) : {Sl.Defs.count.if(Sd.Name.is_eq(_, k), Sl.Defs.count(r1, k)) == 1n : Nat}; %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Sl.Defs.count.if(_, Sl.Defs.count(r1, k)) == 1n : Nat}; Equal.cong(Nat, Nat, n => 1n+n, Sl.Defs.count(r1, k), 0n, hr1_2)); %Equal.sym(Nat, Sl.Defs.count(t6, k), 1n, hcnt) : {Sl.Defs.put.at(Nat.is_gt(_, 1n), t6, d2) == t8 : List<&2, Bk.Def>}; swap_at(pre, d1, d2, r1, hpre2, ek12))) : {apply_changes_inst(t3, D.Instance{_, Nil{}}) == t5 : D.Instance}; %Equal.sym(List<&2, Bk.Def>, t8, t4, K.app.snoc(Bk.Def, pre, d2, r1)) : {apply_changes_inst(t3, D.Instance{_, Nil{}}) == t5 : D.Instance}; %Equal.sym(List<&2, Bk.Def>, t11, t10, K.app.snoc(Bk.Def, pre, d2, r2)) : {t12 == D.Instance{_, Nil{}} : D.Instance}; t7))

def SkOpt.Ok(sk_opt: Maybe<&1, F.Kept<B.Kept>>, ds: List<&2, Bk.Def>, open: List<&2, X.Bytes>) -> Type:
  match sk_opt:
    case None{}:
      Unit
    case Some{sk}:
      Ssp.Kept.Represents(B.Kept, sk, D.Instance{ds, open})

def compile_kept_rep(+i: D.Instance, +fuel: U32) -> Ssp.Kept.Represents(B.Kept, Dm.Check.compile_kept(Dm.Check.compile(i, fuel)), i):
  Tuple{Wk.compiled(i), Ed.none_part(i)}

def with_sync_go(
  can_edit: Bool,
  +same_seq: Bool,
  +old_ds: List<&2, Bk.Def>,
  +old_open: List<&2, X.Bytes>,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  +new_ds: List<&2, Bk.Def>,
  +new_open: List<&2, X.Bytes>,
  +fuel: U32,
  +changes: List<&2, Sl.Change>,
  hsk: SkOpt.Ok(sk_opt, old_ds, old_open),
  es_def: {same_seq == Bool.and(List.is_empty(&2, X.Bytes, old_open), Bool.and(List.is_empty(&2, X.Bytes, new_open), and.same(old_ds, new_ds))) : Bool},
  ec_def: {changes == Bool.pick(List<&2, Sl.Change>, same_seq, Dm.Solver.diff_ordered(old_ds, new_ds), Nil{}) : List<&2, Sl.Change>},
  e_can: {can_edit == Bool.and(same_seq, Nat.is_le(List.length(&2, Sl.Change, changes), 64n)) : Bool},
  -P: F.Kept<B.Kept> -> Type,
  k: @sk1: F.Kept<B.Kept> -> Ssp.Kept.Represents(B.Kept, sk1, D.Instance{new_ds, new_open}) -> P(sk1)
) -> P(Dm.Solver.sync(can_edit, changes, sk_opt, new_ds, new_open, fuel)):
  match can_edit sk_opt hsk:
    case True{} Some{sk} r:
      -t7 = and.same(old_ds, new_ds)
      -t6 = Nat.is_le(List.length(&2, Sl.Change, changes), 64n)
      -t4 = Dm.NameSeq.same(old_ds, new_ds)
      +t3: D.Instance = D.Instance{old_ds, Nil{}}
      -t2 = Dm.Solver.diff_ordered(old_ds, new_ds)
      -t1 = Bool.and(List.is_empty(&2, X.Bytes, new_open), t7)
      -t5 = Bool.and(List.is_empty(&2, X.Bytes, old_open), t1)
      +hs = K.and.l(same_seq, t6, Equal.sym(Bool, True{}, Bool.and(same_seq, t6), e_can))
      +h1 = Equal.trans(Bool, t5, same_seq, True{},
        Equal.sym(Bool, same_seq, t5, es_def), hs)
      +eo_old = list_empty_nil(X.Bytes, old_open, K.and.l(List.is_empty(&2, X.Bytes, old_open), t1, h1))
      +h2 = K.and.r(List.is_empty(&2, X.Bytes, old_open), t1, h1)
      +eo_new = list_empty_nil(X.Bytes, new_open, K.and.l(List.is_empty(&2, X.Bytes, new_open), t7, h2))
      +h3 = K.and.r(List.is_empty(&2, X.Bytes, new_open), t7, h2)
      +h4 = K.and.r(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), t4), h3)
      +hu = K.and.l(Dm.Defs.unique(old_ds), t4, h4)
      +hseq = K.and.r(Dm.Defs.unique(old_ds), t4, h4)
      +ec : {changes == t2 : List<&2, Sl.Change>} =
        Equal.trans(List<&2, Sl.Change>, changes, Bool.pick(List<&2, Sl.Change>, same_seq, t2, Nil{}), t2,
          ec_def,
          (%Equal.sym(Bool, same_seq, True{}, hs) : {Bool.pick(List<&2, Sl.Change>, _, t2, Nil{}) == t2 : List<&2, Sl.Change>}; {==}))
      +ei : {apply_changes_inst(changes, t3) == D.Instance{new_ds, new_open} : D.Instance} =
        (%Equal.sym(List<&2, X.Bytes>, new_open, Nil{}, eo_new) : {apply_changes_inst(changes, t3) == D.Instance{new_ds, _} : D.Instance}
         %Equal.sym(List<&2, Sl.Change>, changes, t2, ec) : {apply_changes_inst(_, t3) == D.Instance{new_ds, Nil{}} : D.Instance}
         diff_ordered_go(old_ds, new_ds, Nil{}, Nm.Trie.empty{}, {==}, hu, hseq))
      r0 : Ssp.Kept.Represents(B.Kept, sk, t3) =
        (%eo_old : Ssp.Kept.Represents(B.Kept, sk, D.Instance{old_ds, _}); r)
      with_apply_changes(changes, sk, t3, r0, P,
        sk1 => r1 => k(sk1, (%ei : Ssp.Kept.Represents(B.Kept, sk1, _); r1)))
    case True{} None{} _:
      k(Dm.Check.compile_kept(Dm.Check.compile(D.Instance{new_ds, new_open}, fuel)), compile_kept_rep(D.Instance{new_ds, new_open}, fuel))
    case False{} _ _:
      k(Dm.Check.compile_kept(Dm.Check.compile(D.Instance{new_ds, new_open}, fuel)), compile_kept_rep(D.Instance{new_ds, new_open}, fuel))

def with_sync_book(
  +old_ds: List<&2, Bk.Def>,
  +old_open: List<&2, X.Bytes>,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  +new_ds: List<&2, Bk.Def>,
  +new_open: List<&2, X.Bytes>,
  +fuel: U32,
  hsk: SkOpt.Ok(sk_opt, old_ds, old_open),
  -P: F.Kept<B.Kept> -> Type,
  k: @sk1: F.Kept<B.Kept> -> Ssp.Kept.Represents(B.Kept, sk1, D.Instance{new_ds, new_open}) -> P(sk1)
) -> P(Dm.Solver.sync_book(old_ds, old_open, sk_opt, new_ds, new_open, fuel)):
  +same_seq = Bool.and(List.is_empty(&2, X.Bytes, old_open),
    Bool.and(List.is_empty(&2, X.Bytes, new_open),
      Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)),
        Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds)))))
  +changes = Bool.pick(List<&2, Sl.Change>, same_seq, Dm.Solver.diff_ordered(old_ds, new_ds), Nil{})
  +can_edit = Bool.and(same_seq, Nat.is_le(List.length(&2, Sl.Change, changes), 64n))
  with_sync_go(can_edit, same_seq, old_ds, old_open, sk_opt, new_ds, new_open, fuel, changes, hsk, {==}, {==}, {==}, P, k)

def compiled_i_eq(c: V.Compiled, +i: D.Instance, r: Ssp.Represents(c, i)) -> {V.Compiled.i(c) == i : D.Instance}:
  match c r:
    case V.Compiled{_, _, _, _, _, _, _, _} Ssp.Compiled.Of{ei, _, _, _, _, _, _, _, _}:
      ei

def instance_same_refl(i: D.Instance) -> Sp.Instance.Same(i, i):
  match i:
    case D.Instance{_, _}:
      Tuple{k => {==}, k => {==}}

def matches_fresh_of_rep(sk: F.Kept<B.Kept>, +ds: List<&2, Bk.Def>, +fuel: U32, r: Ssp.Kept.Represents(B.Kept, sk, D.Instance{ds, Nil{}})) -> Sp.Solver.MatchesFresh(sk, ds, fuel):
  match sk r:
    case F.Kept{+c, _, _} Tuple{+rc, _}:
      +t1: D.Instance = D.Instance{ds, Nil{}}
      Tuple{r, (%Equal.sym(D.Instance, V.Compiled.i(c), t1, compiled_i_eq(c, t1, rc)) : Sp.Instance.Same(_, t1); instance_same_refl(t1))}

def ask_at_f(+f: L.Files, +ss: List<&2, L.Step>, x: R.Reached) -> {L.Kept.f(L.Asked.k(L.Ask.at(f, ss, x))) == f : L.Files}:
  match x:
    case R.Reached{_, _}:
      {==}

def ask_with_f(m: Maybe<&2, List<&2, L.Step>>, me: Maybe<&2, R.Memo>, +f: L.Files, +roots: List<&2, X.Bytes>) -> {L.Kept.f(L.Asked.k(L.Ask.with(m, me, f, roots))) == f : L.Files}:
  match m:
    case Some{+ss}:
      ask_at_f(f, ss, R.Reach.with(L.Memo.or(me, ss), L.Files.all(f), roots))
    case None{}:
      {==}

def ask_preserves_f(k: L.Kept, +roots: List<&2, X.Bytes>) -> {L.Kept.f(L.Asked.k(L.Front.ask(k, roots))) == L.Kept.f(k) : L.Files}:
  match k:
    case L.Kept{+f, Some{+ss}, me}:
      ask_with_f(Some{ss}, me, f, roots)
    case L.Kept{+f, None{}, _}:
      ask_with_f(L.Files.scans(f), None{}, f, roots)

def edit_f_eq(k: L.Kept, +f: L.Files, +path: X.Bytes, +bs: X.Bytes, ef: {L.Kept.f(k) == f : L.Files}) -> {L.Kept.f(L.Kept.edit(k, path, bs)) == L.Kept.f(L.Kept.edit(L.Kept{f, None{}, None{}}, path, bs)) : L.Files}:
  match k ef:
    case L.Kept{+fk, _, _} ef0:
      Equal.cong(L.Files, L.Files, x => L.Kept.f(L.Kept.edit(L.Kept{x, None{}, None{}}, path, bs)), fk, f, ef0)

def State.Good(st: Dm.KeptState, fresh_files: L.Files) -> Type:
  match st:
    case Dm.KeptState{k, ds, open, sk}:
      Fs.Kept.Good(k) & ({L.Kept.f(k) == fresh_files : L.Files} & SkOpt.Ok(sk, ds, open))

def with_after_emit(
  em: Dm.Emitted,
  +k1: L.Kept,
  +old_ds: List<&2, Bk.Def>,
  +old_open: List<&2, X.Bytes>,
  sk: Maybe<&1, F.Kept<B.Kept>>,
  +fuel: U32,
  +f1: L.Files,
  gk1: Fs.Kept.Good(k1),
  ef1: {L.Kept.f(k1) == f1 : L.Files},
  hsk: SkOpt.Ok(sk, old_ds, old_open),
  -P: Dm.KeptState -> Type,
  cont: @st1: Dm.KeptState -> State.Good(st1, f1) -> P(st1)
) -> P(Dm.KeptState.after_emit(em, k1, old_ds, old_open, sk, fuel)):
  match em:
    case Dm.Emitted.ok{+ds}:
      with_sync_book(old_ds, old_open, sk, ds, Nil{}, fuel, hsk,
        sk1 => P(Dm.KeptState{k1, ds, Nil{}, Some{sk1}}),
        sk1 => r1 => cont(Dm.KeptState{k1, ds, Nil{}, Some{sk1}}, Tuple{gk1, Tuple{ef1, r1}}))
    case Dm.Emitted.err{_}:
      cont(Dm.KeptState{k1, old_ds, old_open, sk}, Tuple{gk1, Tuple{ef1, hsk}})

def with_after_ask(
  a: L.Asked,
  +old_ds: List<&2, Bk.Def>,
  +old_open: List<&2, X.Bytes>,
  sk: Maybe<&1, F.Kept<B.Kept>>,
  +fuel: U32,
  +f1: L.Files,
  gk: Fs.Kept.Good(L.Asked.k(a)),
  ef: {L.Kept.f(L.Asked.k(a)) == f1 : L.Files},
  hsk: SkOpt.Ok(sk, old_ds, old_open),
  -P: Dm.KeptState -> Type,
  cont: @st1: Dm.KeptState -> State.Good(st1, f1) -> P(st1)
) -> P(Dm.KeptState.after_ask(a, old_ds, old_open, sk, fuel)):
  match a gk ef:
    case L.Asked{+k1, r} gk1 ef1:
      with_after_emit(Dm.Load.emit(r, False{}, True{}, None{}), k1, old_ds, old_open, sk, fuel, f1, gk1, ef1, hsk, P, cont)

def with_apply_edit(
  st: Dm.KeptState,
  e: Dm.EditStep,
  +fuel: U32,
  +f: L.Files,
  hst: State.Good(st, f),
  -P: Dm.KeptState -> Type,
  cont: @st1: Dm.KeptState -> State.Good(st1, Dm.Files.apply_edits([e], f)) -> P(st1)
) -> P(Dm.KeptState.apply_edit(st, e, fuel)):
  match st e hst:
    case Dm.KeptState{+k, +old_ds, +old_open, sk} Dm.EditStep{+path, +bs, +roots} Tuple{gk, Tuple{ef, hsk}}:
      +k1 = L.Kept.edit(k, path, bs)
      +f1 = L.Kept.f(L.Kept.edit(L.Kept{f, None{}, None{}}, path, bs))
      gk1 = Fs.an_edit_is_good(k, gk, path, bs)
      +ef1 = edit_f_eq(k, f, path, bs, ef)
      +a = L.Front.ask(k1, roots)
      gka = Pair.snd(Fs.Res.Equiv(L.Asked.r(a), L.Fresh(L.Kept.f(k1), roots)), Fs.Kept.Good(L.Asked.k(a)), Fs.kept_asks_as_fresh(k1, roots, gk1))
      +efa = Equal.trans(L.Files, L.Kept.f(L.Asked.k(a)), L.Kept.f(k1), f1, ask_preserves_f(k1, roots), ef1)
      with_after_ask(a, old_ds, old_open, sk, fuel, f1, gka, efa, hsk, P, cont)

def with_replay(
  es: List<&2, Dm.EditStep>,
  st: Dm.KeptState,
  +fuel: U32,
  +f: L.Files,
  hst: State.Good(st, f),
  -P: Dm.KeptState -> Type,
  cont: @st1: Dm.KeptState -> State.Good(st1, Dm.Files.apply_edits(es, f)) -> P(st1)
) -> P(Dm.KeptState.replay(es, st, fuel)):
  match es:
    case Nil{}:
      cont(st, hst)
    case Con{Dm.EditStep{+path, +bs, +roots}, rest}:
      +e : Dm.EditStep = Dm.EditStep{path, bs, roots}
      +f1 = L.Kept.f(L.Kept.edit(L.Kept{f, None{}, None{}}, path, bs))
      with_apply_edit(st, e, fuel, f, hst,
        st1 => P(Dm.KeptState.replay(rest, st1, fuel)),
        st1 => hst1 => with_replay(rest, st1, fuel, f1, hst1, P, cont))

def emit_matches_fresh(
  em: Dm.Emitted,
  +old_ds: List<&2, Bk.Def>,
  +old_open: List<&2, X.Bytes>,
  sk_end: Maybe<&1, F.Kept<B.Kept>>,
  +fuel: U32,
  hsk: SkOpt.Ok(sk_end, old_ds, old_open)
) -> Sp.Emit.MatchesFresh(em, old_ds, old_open, sk_end, fuel):
  match em:
    case Dm.Emitted.err{_}:
      Unit{}
    case Dm.Emitted.ok{+ds}:
      with_sync_book(old_ds, old_open, sk_end, ds, Nil{}, fuel, hsk,
        sk1 => Sp.Solver.MatchesFresh(sk1, ds, fuel),
        sk1 => r1 => matches_fresh_of_rep(sk1, ds, fuel, r1))

def emitted_same_refl(em: Dm.Emitted) -> Sp.Emitted.Same(em, em):
  match em:
    case Dm.Emitted.ok{_}:
      k => {==}
    case Dm.Emitted.err{_}:
      Unit{}

def true_error_of(em: Dm.Emitted, +r: L.Res, +module: Bool, +check_laws: Bool, +stub: Maybe<&2, X.Bytes>,
  e: {Dm.Load.emit(r, module, check_laws, stub) == em : Dm.Emitted}) -> Sp.Emitted.TrueError(em, r, module, check_laws, stub):
  match em:
    case Dm.Emitted.ok{_}:
      Unit{}
    case Dm.Emitted.err{_}:
      (r, (Lp.res_reordered_refl(r), e))

def finish_matches_fresh(
  st: Dm.KeptState,
  +fresh_files: L.Files,
  +final_roots: List<&2, X.Bytes>,
  +fuel: U32,
  hst: State.Good(st, fresh_files)
) -> Sp.AfterEdits.MatchesFresh(st, fresh_files, final_roots, fuel):
  match st hst:
    case Dm.KeptState{+k_end, +ds_end, +open_end, sk_end} Tuple{gk, Tuple{ef, hsk}}:
      -t2 = L.Fresh(L.Kept.f(k_end), final_roots)
      +t1 = L.Asked.r(L.Front.ask(k_end, final_roots))
      +er0 = Pair.fst({t1 == t2 : L.Res}, Fs.Kept.Good(L.Asked.k(L.Front.ask(k_end, final_roots))), Lp.kept_asks_exactly(k_end, final_roots, gk))
      +er = Equal.trans(L.Res, t1, t2, L.Fresh(fresh_files, final_roots),
        er0, (%ef : {t2 == L.Fresh(_, final_roots) : L.Res}; {==}))
      Tuple{Lp.res_equiv_of_eq(t1, L.Fresh(fresh_files, final_roots), er), Tuple{
        (%er : Sp.Load.EmitsSame(t1, _); +module => +check_laws => +stub => (+t3 = Dm.Load.emit(t1, module, check_laws, stub); (emitted_same_refl(t3), true_error_of(t3, t1, module, check_laws, stub, {==})))),
        emit_matches_fresh(Dm.Load.emit(t1, False{}, True{}, None{}), ds_end, open_end, sk_end, fuel, hsk)}}

def Sp.kept_check_equals_fresh_after_edits(bundle, es, final_roots, fuel):
  +k0 = Dm.Kept.no_host(L.Kept.first(bundle))
  +f0 = L.Kept.f(k0)
  with_replay(es, Dm.KeptState{k0, Nil{}, Nil{}, None{}}, fuel, f0, Tuple{Unit{}, Tuple{{==}, Unit{}}},
    st1 => Sp.AfterEdits.MatchesFresh(st1, Dm.Files.apply_edits(es, f0), final_roots, fuel),
    st1 => hst1 => finish_matches_fresh(st1, Dm.Files.apply_edits(es, f0), final_roots, fuel, hst1))
