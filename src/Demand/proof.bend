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
import ../Shared/tree.bend as Tr

# Proofs of src/Demand/spec.bend
# ==============================

# Basic Bool / Maybe helpers
# --------------------------

def bool_and_l(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def is_true(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def bool_and_r(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : is_true(_); Unit{} : Empty))

def bool_and_mk(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

def bool_or_l(+a: Bool, +b: Bool, ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.or(_, b) == True{} : Bool}
  {==}

def bool_or_r(+a: Bool, +b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hb

def is_some_t(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def none_eq_some(-A: Data, -P: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> P:
  Empty.absurd(P, (%Equal.sym(Maybe<&2, A>, None{}, Some{x}, h) : is_some_t(A, _); Unit{} : Empty))

def some_inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, h)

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
      Bool.and(Sp.Spec.has_u32(xs, v), All.Has(r, xs))

def all_has_cons(vs: List<&2, U32>, +x: U32, +xs: List<&2, U32>, +h: {All.Has(vs, xs) == True{} : Bool}) -> {All.Has(vs, Con{x, xs}) == True{} : Bool}:
  match vs:
    case Nil{}:
      {==}
    case Con{+v, +r}:
      +hv = bool_and_l(Sp.Spec.has_u32(xs, v), All.Has(r, xs), h)
      +hr = bool_and_r(Sp.Spec.has_u32(xs, v), All.Has(r, xs), h)
      bool_and_mk(Sp.Spec.has_u32(Con{x, xs}, v), All.Has(r, Con{x, xs}),
        bool_or_r(U32.is_eq(x, v), Sp.Spec.has_u32(xs, v), hv),
        all_has_cons(r, x, xs, hr))

def all_has_refl(xs: List<&2, U32>) -> {All.Has(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      bool_and_mk(Sp.Spec.has_u32(Con{x, r}, x), All.Has(r, Con{x, r}),
        bool_or_l(U32.is_eq(x, x), Sp.Spec.has_u32(r, x), No.eq.same(x)),
        all_has_cons(r, x, r, all_has_refl(r)))

def all_rev_go(
  xs: List<&2, List<&2, U32>>,
  +acc: List<&2, List<&2, U32>>,
  +adj: G.Adj(),
  +start: U32,
  +hxs: {All.Rev(xs, adj, start) == True{} : Bool},
  hacc: {All.Rev(acc, adj, start) == True{} : Bool}
) -> {All.Rev(List.reverse.go(&2, List<&2, U32>, xs, acc), adj, start) == True{} : Bool}:
  match xs:
    case Nil{}:
      hacc
    case Con{+p, +r}:
      +hp = bool_and_l(Rev.Valid(p, adj, start), All.Rev(r, adj, start), hxs)
      +hr = bool_and_r(Rev.Valid(p, adj, start), All.Rev(r, adj, start), hxs)
      all_rev_go(r, Con{p, acc}, adj, start, hr, bool_and_mk(Rev.Valid(p, adj, start), All.Rev(acc, adj, start), hp, hacc))

def rev_go_valid(
  rest: List<&2, U32>,
  +u: U32,
  +acc: List<&2, U32>,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +hr: {Rev.Valid(Con{u, rest}, adj, start) == True{} : Bool},
  hw: {Sp.Walk.Valid(acc, adj, u, goal) == True{} : Bool}
) -> {Sp.Path.Valid(adj, start, goal, List.reverse.go(&2, U32, rest, Con{u, acc})) == True{} : Bool}:
  match rest:
    case Nil{}:
      bool_and_mk(U32.is_eq(u, start), Sp.Walk.Valid(acc, adj, u, goal), hr, hw)
    case Con{+w, +more}:
      +he = bool_and_l(Sp.Spec.has_edge(adj, w, u), Rev.Valid(Con{w, more}, adj, start), hr)
      +hm = bool_and_r(Sp.Spec.has_edge(adj, w, u), Rev.Valid(Con{w, more}, adj, start), hr)
      +hw1 = bool_and_mk(Sp.Spec.has_edge(adj, w, u), Sp.Walk.Valid(acc, adj, u, goal), he, hw)
      rev_go_valid(more, w, Con{u, acc}, adj, start, goal, hm, hw1)

def Enq.back(e: G.Enq) -> List<&2, List<&2, U32>>:
  match e:
    case G.Enq{_, b}:
      b

def enq_step_valid(
  met: Bool,
  +v: U32,
  +u: U32,
  +rest: List<&2, U32>,
  +seen: Tr.Tree<Maybe<&2, Bool>>,
  +back: List<&2, List<&2, U32>>,
  +adj: G.Adj(),
  +start: U32,
  he: {Sp.Spec.has_edge(adj, u, v) == True{} : Bool},
  hp: {Rev.Valid(Con{u, rest}, adj, start) == True{} : Bool},
  hb: {All.Rev(back, adj, start) == True{} : Bool}
) -> {All.Rev(Enq.back(G.Enq.step(met, v, Con{u, rest}, seen, back)), adj, start) == True{} : Bool}:
  match met:
    case True{}:
      hb
    case False{}:
      +hp1 = bool_and_mk(Sp.Spec.has_edge(adj, u, v), Rev.Valid(Con{u, rest}, adj, start), he, hp)
      bool_and_mk(Rev.Valid(Con{v, Con{u, rest}}, adj, start), All.Rev(back, adj, start), hp1, hb)

def enq_all_valid(
  vs: List<&2, U32>,
  +u: U32,
  +rest: List<&2, U32>,
  e: G.Enq,
  +adj: G.Adj(),
  +start: U32,
  +hvs: {All.Has(vs, G.Adj.get(adj, u)) == True{} : Bool},
  +hp: {Rev.Valid(Con{u, rest}, adj, start) == True{} : Bool},
  hb: {All.Rev(Enq.back(e), adj, start) == True{} : Bool}
) -> {All.Rev(Enq.back(G.Enq.all(vs, Con{u, rest}, e)), adj, start) == True{} : Bool}:
  match vs e:
    case Nil{} _:
      hb
    case Con{+v, +more} G.Enq{+seen, +back}:
      +hv = bool_and_l(Sp.Spec.has_u32(G.Adj.get(adj, u), v), All.Has(more, G.Adj.get(adj, u)), hvs)
      +hm = bool_and_r(Sp.Spec.has_u32(G.Adj.get(adj, u), v), All.Has(more, G.Adj.get(adj, u)), hvs)
      enq_all_valid(more, u, rest, G.Enq.step(G.Tab.has(seen, v), v, Con{u, rest}, seen, back), adj, start, hm, hp,
        enq_step_valid(G.Tab.has(seen, v), v, u, rest, seen, back, adj, start, hv, hp, hb))

def bfs_of_enq(
  e: G.Enq,
  +p: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +more: List<&2, List<&2, U32>>,
  +path: List<&2, U32>,
  hm: {All.Rev(more, adj, start) == True{} : Bool},
  hb: {All.Rev(Enq.back(e), adj, start) == True{} : Bool},
  ih: @s: Tr.Tree<Maybe<&2, Bool>> -> @f: List<&2, List<&2, U32>> -> @b: List<&2, List<&2, U32>> ->
    {All.Rev(f, adj, start) == True{} : Bool} -> {All.Rev(b, adj, start) == True{} : Bool} ->
    {G.Path.bfs.go(p, adj, goal, s, f, b) == Some{path} : Maybe<&2, List<&2, U32>>} ->
    {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool},
  hres: {G.Path.bfs.step(G.BfsStep.of_enq(e, more), s => f => b => G.Path.bfs.go(p, adj, goal, s, f, b)) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool}:
  match e:
    case G.Enq{s1, b1}:
      ih(s1, more, b1, hm, hb, hres)

def bfs_expand_valid(
  hit: Bool,
  +p: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +u: U32,
  +ehit: {hit == U32.is_eq(u, goal) : Bool},
  +rest: List<&2, U32>,
  +seen: Tr.Tree<Maybe<&2, Bool>>,
  +more: List<&2, List<&2, U32>>,
  +back: List<&2, List<&2, U32>>,
  +path: List<&2, U32>,
  hp: {Rev.Valid(Con{u, rest}, adj, start) == True{} : Bool},
  hm: {All.Rev(more, adj, start) == True{} : Bool},
  hb: {All.Rev(back, adj, start) == True{} : Bool},
  ih: @s: Tr.Tree<Maybe<&2, Bool>> -> @f: List<&2, List<&2, U32>> -> @b: List<&2, List<&2, U32>> ->
    {All.Rev(f, adj, start) == True{} : Bool} -> {All.Rev(b, adj, start) == True{} : Bool} ->
    {G.Path.bfs.go(p, adj, goal, s, f, b) == Some{path} : Maybe<&2, List<&2, U32>>} ->
    {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool},
  hres: {G.Path.bfs.step(G.BfsStep.if(hit, adj, u, rest, seen, more, back), s => f => b => G.Path.bfs.go(p, adj, goal, s, f, b)) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool}:
  match hit:
    case True{}:
      +ep = some_inj(List<&2, U32>, List.reverse(&2, U32, Con{u, rest}), path, hres)
      %ep : {Sp.Path.Valid(adj, start, goal, _) == True{} : Bool}
      rev_go_valid(rest, u, Nil{}, adj, start, goal, hp, Equal.sym(Bool, True{}, U32.is_eq(u, goal), ehit))
    case False{}:
      +seen1 = Tr.Tree.add(~Bool, seen, u, True{})
      +e1 = G.Enq.all(G.Adj.get(adj, u), Con{u, rest}, G.Enq{seen1, back})
      +hb1 = enq_all_valid(G.Adj.get(adj, u), u, rest, G.Enq{seen1, back}, adj, start, all_has_refl(G.Adj.get(adj, u)), hp, hb)
      bfs_of_enq(e1, p, adj, start, goal, more, path, hm, hb1, ih, hres)

def bfs_valid(
  fuel: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +seen: Tr.Tree<Maybe<&2, Bool>>,
  front: List<&2, List<&2, U32>>,
  back: List<&2, List<&2, U32>>,
  +path: List<&2, U32>,
  +hf: {All.Rev(front, adj, start) == True{} : Bool},
  +hb: {All.Rev(back, adj, start) == True{} : Bool},
  hres: {G.Path.bfs.go(fuel, adj, goal, seen, front, back) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool}:
  match fuel front back:
    case 0n _ _:
      none_eq_some(List<&2, U32>, {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool}, path, hres)
    case 1n++_ Nil{} Nil{}:
      none_eq_some(List<&2, U32>, {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool}, path, hres)
    case 1n++p Nil{} Con{+b, +bs}:
      bfs_valid(p, adj, start, goal, seen, List.reverse(&2, List<&2, U32>, Con{b, bs}), Nil{}, path,
        all_rev_go(Con{b, bs}, Nil{}, adj, start, hb, {==}), {==}, hres)
    case 1n++p Con{Nil{}, +more} +bk:
      +hm = bool_and_r(False{}, All.Rev(more, adj, start), hf)
      bfs_valid(p, adj, start, goal, seen, more, bk, path, hm, hb, hres)
    case 1n++p Con{Con{+u, +rest}, +more} +bk:
      +hp = bool_and_l(Rev.Valid(Con{u, rest}, adj, start), All.Rev(more, adj, start), hf)
      +hm = bool_and_r(Rev.Valid(Con{u, rest}, adj, start), All.Rev(more, adj, start), hf)
      bfs_expand_valid(U32.is_eq(u, goal), p, adj, start, goal, u, {==}, rest, seen, more, bk, path, hp, hm, hb,
        s => f => b => h1 => h2 => hr => bfs_valid(p, adj, start, goal, s, f, b, path, h1, h2, hr),
        hres)

def bfs_start_valid(
  n: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +path: List<&2, U32>,
  h: {G.Path.bfs(n, adj, start, goal) == Some{path} : Maybe<&2, List<&2, U32>>}
) -> {Sp.Path.Valid(adj, start, goal, path) == True{} : Bool}:
  +h0 = bool_and_mk(U32.is_eq(start, start), True{}, No.eq.same(start), {==})
  bfs_valid(n, adj, start, goal, Tr.Tree.none{}, [[start]], Nil{}, path, h0, {==}, h)

def Sp.why_path_is_valid(adj, start, goal, path, h):
  bfs_start_valid(G.Graph.fuel(), adj, start, goal, path, h)

# Proof of cost_reports_recorded_steps
# ------------------------------------

def Sp.cost_reports_recorded_steps(costs, k, given, left, h):
  +v = U32.add(Dm.Cost.get(costs, k), U32.sub(given, left))
  %Equal.sym(Bool, U32.is_ge(given, left), True{}, h) : {Dm.Cost.get(Nm.Trie.set(U32, k, Some{U32.add(Dm.Cost.get(costs, k), Bool.pick(U32, _, U32.sub(given, left), 0))}, costs), k) == v : U32}
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0),
    Nm.Trie.get(U32, k, Nm.Trie.set(U32, k, Some{v}, costs)), Some{v},
    Np.get.same(U32, k, Some{v}, costs))

# Proof of edit_advances_revision
# -------------------------------

def Sp.edit_advances_revision(meta, sk, cur, path, bs):
  match meta:
    case Dm.Meta{kept, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, +rev}:
      ({==}, {==})

# Proofs of check_soundness and check_hints_sound
# -----------------------------------------------

def Sp.check_soundness(i, batch, implied, s, h, fuel, limits):
  Me.page_law(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, batch, implied, s, h, fuel, limits)

def Sp.check_hints_sound(i, batch, implied, s, h, fuel, limits):
  Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps)(i, batch, implied, s, h, fuel, limits)

# Proof of kept_check_equals_fresh_after_edits
# --------------------------------------------

def false_eq_true(-P: Type, h: {False{} == True{} : Bool}) -> P:
  Empty.absurd(P, (%Equal.sym(Bool, False{}, True{}, h) : is_true(_); Unit{} : Empty))

def def_same_eq(+d1: Bk.Def, +d2: Bk.Def, +h: {En.Def.same(Some{d1}, Some{d2}) == True{} : Bool}) -> {d1 == d2 : Bk.Def}:
  some_inj(Bk.Def, d1, d2, Ism.defs.eq(Some{d1}, Some{d2}, h))

def list_empty_nil(-A: Data, xs: List<&2, A>, h: {List.is_empty(&2, A, xs) == True{} : Bool}) -> {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, r}:
      false_eq_true({Con{x, r} == Nil{} : List<&2, A>}, h)

def is_zero_nat(n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+_:
      Empty

def succ_eq_zero(-P: Type, -n: Nat, h: {1n+n == 0n : Nat}) -> P:
  Empty.absurd(P, (%Equal.sym(Nat, 1n+n, 0n, h) : is_zero_nat(_); Unit{} : Empty))

def append_snoc(-A: Data, xs: List<&2, A>, +y: A, +zs: List<&2, A>) -> {List.append(&2, A, xs, Con{y, zs}) == List.append(&2, A, List.append(&2, A, xs, [y]), zs) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, r => Con{x, r}, List.append(&2, A, rest, Con{y, zs}), List.append(&2, A, List.append(&2, A, rest, [y]), zs), append_snoc(A, rest, y, zs))

def count_if_add(b: Bool, n: Nat, m: Nat) -> {Sl.Defs.count.if(b, Nat.add(n, m)) == Nat.add(Sl.Defs.count.if(b, n), m) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def count_append(a: List<&2, Bk.Def>, +b: List<&2, Bk.Def>, +k: X.Bytes) -> {Sl.Defs.count(List.append(&2, Bk.Def, a, b), k) == Nat.add(Sl.Defs.count(a, k), Sl.Defs.count(b, k)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      %Equal.sym(Nat, Sl.Defs.count(List.append(&2, Bk.Def, r, b), k), Nat.add(Sl.Defs.count(r, k), Sl.Defs.count(b, k)), count_append(r, b, k)) :
        {Sl.Defs.count.if(Sd.Name.is_eq(Sl.Def.name(d), k), _) == Nat.add(Sl.Defs.count.if(Sd.Name.is_eq(Sl.Def.name(d), k), Sl.Defs.count(r, k)), Sl.Defs.count(b, k)) : Nat}
      count_if_add(Sd.Name.is_eq(Sl.Def.name(d), k), Sl.Defs.count(r, k), Sl.Defs.count(b, k))

def unique_step_hit(hit: Bool, more: Unit -> Bool, h: {Dm.Defs.unique_step(hit, more) == True{} : Bool}) -> {hit == False{} : Bool}:
  match hit:
    case True{}:
      false_eq_true({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def unique_step_more(hit: Bool, more: Unit -> Bool, h: {Dm.Defs.unique_step(hit, more) == True{} : Bool}) -> {more(Unit{}) == True{} : Bool}:
  match hit:
    case True{}:
      false_eq_true({more(Unit{}) == True{} : Bool}, h)
    case False{}:
      h

def maybe_is_some_false(m: Maybe<&2, Unit>, h: {Maybe.is_some(&2, Unit, m) == False{} : Bool}) -> {m == None{} : Maybe<&2, Unit>}:
  match m:
    case None{}:
      {==}
    case Some{u}:
      false_eq_true({Some{u} == None{} : Maybe<&2, Unit>}, Equal.sym(Bool, True{}, False{}, h))

def unique_seen_step(
  eq: Bool,
  +j: X.Bytes,
  +k: X.Bytes,
  +rest: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  eb: {Sd.Name.is_eq(j, k) == eq : Bool},
  h_u: {Dm.Defs.unique_step(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)), u => Dm.Defs.unique_from(rest, Nm.Trie.set(Unit, j, Some{Unit{}}, seen))) == True{} : Bool},
  h_in: {Nm.Trie.get(Unit, k, seen) == Some{Unit{}} : Maybe<&2, Unit>},
  ih: @s: Nm.Trie<Unit> -> {Dm.Defs.unique_from(rest, s) == True{} : Bool} -> {Nm.Trie.get(Unit, k, s) == Some{Unit{}} : Maybe<&2, Unit>} -> {Sl.Defs.count(rest, k) == 0n : Nat}
) -> {Sl.Defs.count.if(eq, Sl.Defs.count(rest, k)) == 0n : Nat}:
  match eq:
    case True{}:
      +ejk = Np.name.eq(j, k, eb)
      +hnone = maybe_is_some_false(Nm.Trie.get(Unit, j, seen), unique_step_hit(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)), u => Dm.Defs.unique_from(rest, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)), h_u))
      +hcon : {None{} == Some{Unit{}} : Maybe<&2, Unit>} =
        Equal.trans(Maybe<&2, Unit>, None{}, Nm.Trie.get(Unit, j, seen), Some{Unit{}},
          Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, seen), None{}, hnone),
          (%Equal.sym(X.Bytes, j, k, ejk) : {Nm.Trie.get(Unit, _, seen) == Some{Unit{}} : Maybe<&2, Unit>}; h_in))
      none_eq_some(Unit, {1n+Sl.Defs.count(rest, k) == 0n : Nat}, Unit{}, hcon)
    case False{}:
      +hrest = unique_step_more(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)), u => Dm.Defs.unique_from(rest, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)), h_u)
      +hseen1 : {Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)) == Some{Unit{}} : Maybe<&2, Unit>} =
        Equal.trans(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)), Nm.Trie.get(Unit, k, seen), Some{Unit{}},
          Np.get.other(Unit, k, j, Some{Unit{}}, seen, Np.name.sym(j, k, eb)), h_in)
      ih(Nm.Trie.set(Unit, j, Some{Unit{}}, seen), hrest, hseen1)

def unique_seen_zero(
  ds: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +k: X.Bytes,
  h_u: {Dm.Defs.unique_from(ds, seen) == True{} : Bool},
  h_in: {Nm.Trie.get(Unit, k, seen) == Some{Unit{}} : Maybe<&2, Unit>}
) -> {Sl.Defs.count(ds, k) == 0n : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      unique_seen_step(Sd.Name.is_eq(j, k), j, k, rest, seen, {==}, h_u, h_in,
        s => hu => hi => unique_seen_zero(rest, s, k, hu, hi))

def all_in_trie(pre: List<&2, Bk.Def>, +seen: Nm.Trie<Unit>) -> Bool:
  match pre:
    case Nil{}:
      True{}
    case Con{Bk.Def{j, _, _, _}, rest}:
      Bool.and(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)), all_in_trie(rest, seen))

def all_in_trie_count_step(
  eq: Bool,
  +j: X.Bytes,
  +k: X.Bytes,
  +rest: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +eb: {Sd.Name.is_eq(j, k) == eq : Bool},
  +hsome: {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)) == True{} : Bool},
  +hnone: {Nm.Trie.get(Unit, k, seen) == None{} : Maybe<&2, Unit>},
  ih: {Sl.Defs.count(rest, k) == 0n : Nat}
) -> {Sl.Defs.count.if(eq, Sl.Defs.count(rest, k)) == 0n : Nat}:
  match eq:
    case True{}:
      +ejk = Np.name.eq(j, k, eb)
      +hnone_j : {Nm.Trie.get(Unit, j, seen) == None{} : Maybe<&2, Unit>} =
        (%Equal.sym(X.Bytes, j, k, ejk) : {Nm.Trie.get(Unit, _, seen) == None{} : Maybe<&2, Unit>}; hnone)
      +hcon : {False{} == True{} : Bool} =
        (%hnone_j : {Maybe.is_some(&2, Unit, _) == True{} : Bool}; hsome)
      false_eq_true({1n+Sl.Defs.count(rest, k) == 0n : Nat}, hcon)
    case False{}:
      ih

def all_in_trie_count_zero(
  pre: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +k: X.Bytes,
  +hall: {all_in_trie(pre, seen) == True{} : Bool},
  +hnone: {Nm.Trie.get(Unit, k, seen) == None{} : Maybe<&2, Unit>}
) -> {Sl.Defs.count(pre, k) == 0n : Nat}:
  match pre:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, _, _, _}, +rest}:
      +hsome = bool_and_l(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)), all_in_trie(rest, seen), hall)
      +hrest = bool_and_r(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, seen)), all_in_trie(rest, seen), hall)
      all_in_trie_count_step(Sd.Name.is_eq(j, k), j, k, rest, seen, {==}, hsome, hnone,
        all_in_trie_count_zero(rest, seen, k, hrest, hnone))

def is_some_set(
  eq: Bool,
  +x: X.Bytes,
  +j: X.Bytes,
  +seen: Nm.Trie<Unit>,
  +eb: {Sd.Name.is_eq(x, j) == eq : Bool},
  hsome: {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, x, seen)) == True{} : Bool}
) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, x, Nm.Trie.set(Unit, j, Some{Unit{}}, seen))) == True{} : Bool}:
  match eq:
    case True{}:
      +exj = Np.name.eq(x, j, eb)
      %Equal.sym(X.Bytes, x, j, exj) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, seen))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, seen)) :
        {Maybe.is_some(&2, Unit, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, x, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)), Nm.Trie.get(Unit, x, seen),
        Np.get.other(Unit, x, j, Some{Unit{}}, seen, eb)) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}
      hsome

def all_in_trie_snoc(
  pre: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +j: X.Bytes,
  +T: Bk.Term,
  +v: Bk.Term,
  +o: Bool,
  +hall: {all_in_trie(pre, seen) == True{} : Bool}
) -> {all_in_trie(List.append(&2, Bk.Def, pre, [Bk.Def{j, T, v, o}]), Nm.Trie.set(Unit, j, Some{Unit{}}, seen)) == True{} : Bool}:
  match pre:
    case Nil{}:
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, seen)), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, seen)) :
        {Bool.and(Maybe.is_some(&2, Unit, _), True{}) == True{} : Bool}
      {==}
    case Con{Bk.Def{+x, _, _, _}, +rest}:
      +hsome = bool_and_l(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, x, seen)), all_in_trie(rest, seen), hall)
      +hrest = bool_and_r(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, x, seen)), all_in_trie(rest, seen), hall)
      +h1 = is_some_set(Sd.Name.is_eq(x, j), x, j, seen, {==}, hsome)
      +h2 = all_in_trie_snoc(rest, seen, j, T, v, o, hrest)
      %Equal.sym(Bool, Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, x, Nm.Trie.set(Unit, j, Some{Unit{}}, seen))), True{}, h1) :
        {Bool.and(_, all_in_trie(List.append(&2, Bk.Def, rest, [Bk.Def{j, T, v, o}]), Nm.Trie.set(Unit, j, Some{Unit{}}, seen))) == True{} : Bool}
      h2

def swap_step(
  eq: Bool,
  +x: Bk.Def,
  +xs: List<&2, Bk.Def>,
  +d1: Bk.Def,
  +d2: Bk.Def,
  +r1: List<&2, Bk.Def>,
  eb: {Sd.Name.is_eq(Sl.Def.name(x), Sl.Def.name(d2)) == eq : Bool},
  hcnt: {Sl.Defs.count.if(eq, Sl.Defs.count(xs, Sl.Def.name(d2))) == 0n : Nat},
  ih: {Sl.Defs.count(xs, Sl.Def.name(d2)) == 0n : Nat} -> {Sl.Defs.swap(List.append(&2, Bk.Def, xs, Con{d1, r1}), d2) == List.append(&2, Bk.Def, xs, Con{d2, r1}) : List<&2, Bk.Def>}
) -> {Sl.Defs.put.if(eq, d2, x, u => Sl.Defs.swap(List.append(&2, Bk.Def, xs, Con{d1, r1}), d2), List.append(&2, Bk.Def, xs, Con{d1, r1})) == Con{x, List.append(&2, Bk.Def, xs, Con{d2, r1})} : List<&2, Bk.Def>}:
  match eq:
    case True{}:
      succ_eq_zero({Con{d2, List.append(&2, Bk.Def, xs, Con{d1, r1})} == Con{x, List.append(&2, Bk.Def, xs, Con{d2, r1})} : List<&2, Bk.Def>}, Sl.Defs.count(xs, Sl.Def.name(d2)), hcnt)
    case False{}:
      Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, t => Con{x, t},
        Sl.Defs.swap(List.append(&2, Bk.Def, xs, Con{d1, r1}), d2),
        List.append(&2, Bk.Def, xs, Con{d2, r1}), ih(hcnt))

def swap_at(
  pre: List<&2, Bk.Def>,
  +d1: Bk.Def,
  +d2: Bk.Def,
  +r1: List<&2, Bk.Def>,
  hpre: {Sl.Defs.count(pre, Sl.Def.name(d2)) == 0n : Nat},
  ename: {Sl.Def.name(d1) == Sl.Def.name(d2) : X.Bytes}
) -> {Sl.Defs.swap(List.append(&2, Bk.Def, pre, Con{d1, r1}), d2) == List.append(&2, Bk.Def, pre, Con{d2, r1}) : List<&2, Bk.Def>}:
  match pre:
    case Nil{}:
      %Equal.sym(X.Bytes, Sl.Def.name(d1), Sl.Def.name(d2), ename) : {Sl.Defs.put.if(Sd.Name.is_eq(_, Sl.Def.name(d2)), d2, d1, u => Sl.Defs.swap(r1, d2), r1) == Con{d2, r1} : List<&2, Bk.Def>}
      %Equal.sym(Bool, Sd.Name.is_eq(Sl.Def.name(d2), Sl.Def.name(d2)), True{}, Np.name.refl(Sl.Def.name(d2))) : {Sl.Defs.put.if(_, d2, d1, u => Sl.Defs.swap(r1, d2), r1) == Con{d2, r1} : List<&2, Bk.Def>}
      {==}
    case Con{+x, +xs}:
      swap_step(Sd.Name.is_eq(Sl.Def.name(x), Sl.Def.name(d2)), x, xs, d1, d2, r1, {==}, hpre,
        h => swap_at(xs, d1, d2, r1, h, ename))

def put_at(
  +pre: List<&2, Bk.Def>,
  +d1: Bk.Def,
  +d2: Bk.Def,
  +r1: List<&2, Bk.Def>,
  +hpre: {Sl.Defs.count(pre, Sl.Def.name(d2)) == 0n : Nat},
  hr1: {Sl.Defs.count(r1, Sl.Def.name(d2)) == 0n : Nat},
  +ename: {Sl.Def.name(d1) == Sl.Def.name(d2) : X.Bytes}
) -> {Sl.Defs.put(List.append(&2, Bk.Def, pre, Con{d1, r1}), d2) == List.append(&2, Bk.Def, pre, Con{d2, r1}) : List<&2, Bk.Def>}:
  +k = Sl.Def.name(d2)
  +hcnt : {Sl.Defs.count(List.append(&2, Bk.Def, pre, Con{d1, r1}), k) == 1n : Nat} =
    (%Equal.sym(Nat, Sl.Defs.count(List.append(&2, Bk.Def, pre, Con{d1, r1}), k), Nat.add(Sl.Defs.count(pre, k), Sl.Defs.count(Con{d1, r1}, k)), count_append(pre, Con{d1, r1}, k)) : {_ == 1n : Nat}
     %Equal.sym(Nat, Sl.Defs.count(pre, k), 0n, hpre) : {Nat.add(_, Sl.Defs.count(Con{d1, r1}, k)) == 1n : Nat}
     %Equal.sym(X.Bytes, Sl.Def.name(d1), k, ename) : {Sl.Defs.count.if(Sd.Name.is_eq(_, k), Sl.Defs.count(r1, k)) == 1n : Nat}
     %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Sl.Defs.count.if(_, Sl.Defs.count(r1, k)) == 1n : Nat}
     Equal.cong(Nat, Nat, n => 1n+n, Sl.Defs.count(r1, k), 0n, hr1))
  %Equal.sym(Nat, Sl.Defs.count(List.append(&2, Bk.Def, pre, Con{d1, r1}), k), 1n, hcnt) :
    {Sl.Defs.put.at(Nat.is_gt(_, 1n), List.append(&2, Bk.Def, pre, Con{d1, r1}), d2) == List.append(&2, Bk.Def, pre, Con{d2, r1}) : List<&2, Bk.Def>}
  swap_at(pre, d1, d2, r1, hpre, ename)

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

def diff_ordered_step(
  same: Bool,
  +d1: Bk.Def,
  +d2: Bk.Def,
  +r1: List<&2, Bk.Def>,
  +r2: List<&2, Bk.Def>,
  +pre: List<&2, Bk.Def>,
  es: {En.Def.same(Some{d1}, Some{d2}) == same : Bool},
  hpre: {Sl.Defs.count(pre, Sl.Def.name(d2)) == 0n : Nat},
  hr1: {Sl.Defs.count(r1, Sl.Def.name(d2)) == 0n : Nat},
  ename: {Sl.Def.name(d1) == Sl.Def.name(d2) : X.Bytes},
  ih: {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r1), Nil{}}) ==
       D.Instance{List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r2), Nil{}} : D.Instance}
) -> {apply_changes_inst(Bool.pick(List<&2, Sl.Change>, same, Dm.Solver.diff_ordered(r1, r2), Con{Sl.Change.put{d2, False{}}, Dm.Solver.diff_ordered(r1, r2)}),
        D.Instance{List.append(&2, Bk.Def, pre, Con{d1, r1}), Nil{}}) ==
      D.Instance{List.append(&2, Bk.Def, pre, Con{d2, r2}), Nil{}} : D.Instance}:
  match same:
    case True{}:
      +ed = def_same_eq(d1, d2, es)
      %Equal.sym(Bk.Def, d1, d2, ed) :
        {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{List.append(&2, Bk.Def, pre, Con{_, r1}), Nil{}}) ==
         D.Instance{List.append(&2, Bk.Def, pre, Con{d2, r2}), Nil{}} : D.Instance}
      %Equal.sym(List<&2, Bk.Def>, List.append(&2, Bk.Def, pre, Con{d2, r1}), List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r1), append_snoc(Bk.Def, pre, d2, r1)) :
        {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{_, Nil{}}) == D.Instance{List.append(&2, Bk.Def, pre, Con{d2, r2}), Nil{}} : D.Instance}
      %Equal.sym(List<&2, Bk.Def>, List.append(&2, Bk.Def, pre, Con{d2, r2}), List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r2), append_snoc(Bk.Def, pre, d2, r2)) :
        {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r1), Nil{}}) == D.Instance{_, Nil{}} : D.Instance}
      ih
    case False{}:
      %Equal.sym(List<&2, Bk.Def>, Sl.Defs.put(List.append(&2, Bk.Def, pre, Con{d1, r1}), d2), List.append(&2, Bk.Def, pre, Con{d2, r1}), put_at(pre, d1, d2, r1, hpre, hr1, ename)) :
        {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{_, Nil{}}) == D.Instance{List.append(&2, Bk.Def, pre, Con{d2, r2}), Nil{}} : D.Instance}
      %Equal.sym(List<&2, Bk.Def>, List.append(&2, Bk.Def, pre, Con{d2, r1}), List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r1), append_snoc(Bk.Def, pre, d2, r1)) :
        {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{_, Nil{}}) == D.Instance{List.append(&2, Bk.Def, pre, Con{d2, r2}), Nil{}} : D.Instance}
      %Equal.sym(List<&2, Bk.Def>, List.append(&2, Bk.Def, pre, Con{d2, r2}), List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r2), append_snoc(Bk.Def, pre, d2, r2)) :
        {apply_changes_inst(Dm.Solver.diff_ordered(r1, r2), D.Instance{List.append(&2, Bk.Def, List.append(&2, Bk.Def, pre, [d2]), r1), Nil{}}) == D.Instance{_, Nil{}} : D.Instance}
      ih

def diff_ordered_go(
  old_ds: List<&2, Bk.Def>,
  new_ds: List<&2, Bk.Def>,
  +pre: List<&2, Bk.Def>,
  +seen: Nm.Trie<Unit>,
  +hps: {all_in_trie(pre, seen) == True{} : Bool},
  +hu: {Dm.Defs.unique_from(old_ds, seen) == True{} : Bool},
  +hseq: {Dm.NameSeq.same(old_ds, new_ds) == True{} : Bool}
) -> {apply_changes_inst(Dm.Solver.diff_ordered(old_ds, new_ds), D.Instance{List.append(&2, Bk.Def, pre, old_ds), Nil{}}) ==
      D.Instance{List.append(&2, Bk.Def, pre, new_ds), Nil{}} : D.Instance}:
  match old_ds new_ds:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d2, r2}:
      false_eq_true({D.Instance{List.append(&2, Bk.Def, pre, Nil{}), Nil{}} == D.Instance{List.append(&2, Bk.Def, pre, Con{d2, r2}), Nil{}} : D.Instance}, hseq)
    case Con{d1, r1} Nil{}:
      false_eq_true({D.Instance{List.append(&2, Bk.Def, pre, Con{d1, r1}), Nil{}} == D.Instance{List.append(&2, Bk.Def, pre, Nil{}), Nil{}} : D.Instance}, hseq)
    case Con{Bk.Def{+k1, +t1, +v1, +o1}, +r1} Con{Bk.Def{+k2, +t2, +v2, +o2}, +r2}:
      +d1 : Bk.Def = Bk.Def{k1, t1, v1, o1}
      +d2 : Bk.Def = Bk.Def{k2, t2, v2, o2}
      +ek12 = Np.name.eq(k1, k2, bool_and_l(Sd.Name.is_eq(k1, k2), Dm.NameSeq.same(r1, r2), hseq))
      +hseq_r = bool_and_r(Sd.Name.is_eq(k1, k2), Dm.NameSeq.same(r1, r2), hseq)
      +hnone1 = maybe_is_some_false(Nm.Trie.get(Unit, k1, seen), unique_step_hit(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k1, seen)), u => Dm.Defs.unique_from(r1, Nm.Trie.set(Unit, k1, Some{Unit{}}, seen)), hu))
      +hu_r = unique_step_more(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k1, seen)), u => Dm.Defs.unique_from(r1, Nm.Trie.set(Unit, k1, Some{Unit{}}, seen)), hu)
      +hpre1 = all_in_trie_count_zero(pre, seen, k1, hps, hnone1)
      +hpre2 : {Sl.Defs.count(pre, k2) == 0n : Nat} = (%ek12 : {Sl.Defs.count(pre, _) == 0n : Nat}; hpre1)
      +hr1_1 = unique_seen_zero(r1, Nm.Trie.set(Unit, k1, Some{Unit{}}, seen), k1, hu_r, Np.get.same(Unit, k1, Some{Unit{}}, seen))
      +hr1_2 : {Sl.Defs.count(r1, k2) == 0n : Nat} = (%ek12 : {Sl.Defs.count(r1, _) == 0n : Nat}; hr1_1)
      +hps1 : {all_in_trie(List.append(&2, Bk.Def, pre, [d2]), Nm.Trie.set(Unit, k1, Some{Unit{}}, seen)) == True{} : Bool} =
        (%Equal.sym(X.Bytes, k1, k2, ek12) : {all_in_trie(List.append(&2, Bk.Def, pre, [Bk.Def{k2, t2, v2, o2}]), Nm.Trie.set(Unit, _, Some{Unit{}}, seen)) == True{} : Bool};
         all_in_trie_snoc(pre, seen, k2, t2, v2, o2, hps))
      diff_ordered_step(En.Def.same(Some{d1}, Some{d2}), d1, d2, r1, r2, pre, {==}, hpre2, hr1_2, ek12,
        diff_ordered_go(r1, r2, List.append(&2, Bk.Def, pre, [d2]), Nm.Trie.set(Unit, k1, Some{Unit{}}, seen), hps1, hu_r, hseq_r))

def diff_ordered_exact(
  +old_ds: List<&2, Bk.Def>,
  +new_ds: List<&2, Bk.Def>,
  hu: {Dm.Defs.unique(old_ds) == True{} : Bool},
  hseq: {Dm.NameSeq.same(old_ds, new_ds) == True{} : Bool}
) -> {apply_changes_inst(Dm.Solver.diff_ordered(old_ds, new_ds), D.Instance{old_ds, Nil{}}) == D.Instance{new_ds, Nil{}} : D.Instance}:
  diff_ordered_go(old_ds, new_ds, Nil{}, Nm.Trie.empty{}, {==}, hu, hseq)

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
  es_def: {same_seq == Bool.and(List.is_empty(&2, X.Bytes, old_open), Bool.and(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds))))) : Bool},
  ec_def: {changes == Bool.pick(List<&2, Sl.Change>, same_seq, Dm.Solver.diff_ordered(old_ds, new_ds), Nil{}) : List<&2, Sl.Change>},
  e_can: {can_edit == Bool.and(same_seq, Nat.is_le(List.length(&2, Sl.Change, changes), 64n)) : Bool},
  -P: F.Kept<B.Kept> -> Type,
  k: @sk1: F.Kept<B.Kept> -> Ssp.Kept.Represents(B.Kept, sk1, D.Instance{new_ds, new_open}) -> P(sk1)
) -> P(Dm.Solver.sync(can_edit, changes, sk_opt, new_ds, new_open, fuel)):
  match can_edit sk_opt hsk:
    case True{} Some{sk} r:
      +hs = bool_and_l(same_seq, Nat.is_le(List.length(&2, Sl.Change, changes), 64n), Equal.sym(Bool, True{}, Bool.and(same_seq, Nat.is_le(List.length(&2, Sl.Change, changes), 64n)), e_can))
      +h1 = Equal.trans(Bool, Bool.and(List.is_empty(&2, X.Bytes, old_open), Bool.and(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds))))), same_seq, True{},
        Equal.sym(Bool, same_seq, Bool.and(List.is_empty(&2, X.Bytes, old_open), Bool.and(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds))))), es_def), hs)
      +eo_old = list_empty_nil(X.Bytes, old_open, bool_and_l(List.is_empty(&2, X.Bytes, old_open), Bool.and(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds)))), h1))
      +h2 = bool_and_r(List.is_empty(&2, X.Bytes, old_open), Bool.and(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds)))), h1)
      +eo_new = list_empty_nil(X.Bytes, new_open, bool_and_l(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds))), h2))
      +h3 = bool_and_r(List.is_empty(&2, X.Bytes, new_open), Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds))), h2)
      +h4 = bool_and_r(Bool.not(List.is_empty(&2, Bk.Def, old_ds)), Bool.and(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds)), h3)
      +hu = bool_and_l(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds), h4)
      +hseq = bool_and_r(Dm.Defs.unique(old_ds), Dm.NameSeq.same(old_ds, new_ds), h4)
      +ec : {changes == Dm.Solver.diff_ordered(old_ds, new_ds) : List<&2, Sl.Change>} =
        Equal.trans(List<&2, Sl.Change>, changes, Bool.pick(List<&2, Sl.Change>, same_seq, Dm.Solver.diff_ordered(old_ds, new_ds), Nil{}), Dm.Solver.diff_ordered(old_ds, new_ds),
          ec_def,
          (%Equal.sym(Bool, same_seq, True{}, hs) : {Bool.pick(List<&2, Sl.Change>, _, Dm.Solver.diff_ordered(old_ds, new_ds), Nil{}) == Dm.Solver.diff_ordered(old_ds, new_ds) : List<&2, Sl.Change>}; {==}))
      +ei : {apply_changes_inst(changes, D.Instance{old_ds, Nil{}}) == D.Instance{new_ds, new_open} : D.Instance} =
        (%Equal.sym(List<&2, X.Bytes>, new_open, Nil{}, eo_new) : {apply_changes_inst(changes, D.Instance{old_ds, Nil{}}) == D.Instance{new_ds, _} : D.Instance}
         %Equal.sym(List<&2, Sl.Change>, changes, Dm.Solver.diff_ordered(old_ds, new_ds), ec) : {apply_changes_inst(_, D.Instance{old_ds, Nil{}}) == D.Instance{new_ds, Nil{}} : D.Instance}
         diff_ordered_exact(old_ds, new_ds, hu, hseq))
      r0 : Ssp.Kept.Represents(B.Kept, sk, D.Instance{old_ds, Nil{}}) =
        (%eo_old : Ssp.Kept.Represents(B.Kept, sk, D.Instance{old_ds, _}); r)
      with_apply_changes(changes, sk, D.Instance{old_ds, Nil{}}, r0, P,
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
      Tuple{+k => {==}, +k => {==}}

def instance_same_of_eq(-a: D.Instance, +b: D.Instance, e: {a == b : D.Instance}) -> Sp.Instance.Same(a, b):
  %Equal.sym(D.Instance, a, b, e) : Sp.Instance.Same(_, b)
  instance_same_refl(b)

def matches_fresh_of_rep(sk: F.Kept<B.Kept>, +ds: List<&2, Bk.Def>, +fuel: U32, r: Ssp.Kept.Represents(B.Kept, sk, D.Instance{ds, Nil{}})) -> Sp.Solver.MatchesFresh(sk, ds, fuel):
  match sk r:
    case F.Kept{+c, held, st} Tuple{+rc, hst}:
      Tuple{Tuple{rc, hst}, instance_same_of_eq(V.Compiled.i(c), D.Instance{ds, Nil{}}, compiled_i_eq(c, D.Instance{ds, Nil{}}, rc))}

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
      +k => {==}
    case Dm.Emitted.err{_}:
      Unit{}

def true_error_of(em: Dm.Emitted, +r: L.Res, +module: Bool, +check_laws: Bool, +stub: Maybe<&2, X.Bytes>,
  e: {Dm.Load.emit(r, module, check_laws, stub) == em : Dm.Emitted}) -> Sp.Emitted.TrueError(em, r, module, check_laws, stub):
  match em:
    case Dm.Emitted.ok{_}:
      Unit{}
    case Dm.Emitted.err{_}:
      (r, (Lp.res_reordered_refl(r), e))

def emits_same_of_eq(+a: L.Res, +b: L.Res, e: {a == b : L.Res}) -> Sp.Load.EmitsSame(a, b):
  %e : Sp.Load.EmitsSame(a, _)
  +module => +check_laws => +stub =>
    (emitted_same_refl(Dm.Load.emit(a, module, check_laws, stub)),
      true_error_of(Dm.Load.emit(a, module, check_laws, stub), a, module, check_laws, stub, {==}))

def finish_matches_fresh(
  st: Dm.KeptState,
  +fresh_files: L.Files,
  +final_roots: List<&2, X.Bytes>,
  +fuel: U32,
  hst: State.Good(st, fresh_files)
) -> Sp.AfterEdits.MatchesFresh(st, fresh_files, final_roots, fuel):
  match st hst:
    case Dm.KeptState{+k_end, +ds_end, +open_end, sk_end} Tuple{gk, Tuple{ef, hsk}}:
      +er0 = Pair.fst({L.Asked.r(L.Front.ask(k_end, final_roots)) == L.Fresh(L.Kept.f(k_end), final_roots) : L.Res}, Fs.Kept.Good(L.Asked.k(L.Front.ask(k_end, final_roots))), Lp.kept_asks_exactly(k_end, final_roots, gk))
      +er = Equal.trans(L.Res, L.Asked.r(L.Front.ask(k_end, final_roots)), L.Fresh(L.Kept.f(k_end), final_roots), L.Fresh(fresh_files, final_roots),
        er0, Equal.cong(L.Files, L.Res, x => L.Fresh(x, final_roots), L.Kept.f(k_end), fresh_files, ef))
      Tuple{Lp.res_equiv_of_eq(L.Asked.r(L.Front.ask(k_end, final_roots)), L.Fresh(fresh_files, final_roots), er), Tuple{
        emits_same_of_eq(L.Asked.r(L.Front.ask(k_end, final_roots)), L.Fresh(fresh_files, final_roots), er),
        emit_matches_fresh(Dm.Load.emit(L.Asked.r(L.Front.ask(k_end, final_roots)), False{}, True{}, None{}), ds_end, open_end, sk_end, fuel, hsk)}}

def Sp.kept_check_equals_fresh_after_edits(bundle, es, final_roots, fuel):
  +k0 = Dm.Kept.no_host(L.Kept.first(bundle))
  +f0 = L.Kept.f(k0)
  with_replay(es, Dm.KeptState{k0, Nil{}, Nil{}, None{}}, fuel, f0, Tuple{Unit{}, Tuple{{==}, Unit{}}},
    st1 => Sp.AfterEdits.MatchesFresh(st1, Dm.Files.apply_edits(es, f0), final_roots, fuel),
    st1 => hst1 => finish_matches_fresh(st1, Dm.Files.apply_edits(es, f0), final_roots, fuel, hst1))
