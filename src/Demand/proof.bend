import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Book/Same/impl.bend as Sm
import ../Book/Same/proof.bend as Smp
import ../Compiler/Names/impl.bend as Nm
import ../Compiler/Names/proof.bend as Np
import ../Compiler/shared/wasm/numop.bend as No
import ../Incremental/Engine/impl.bend as En
import ../Incremental/Engine/proofs/same.bend as Ism
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/reach.bend as R
import ../Front/Load/impl.bend as L
import ../Front/Load/spec.bend as Fs
import ../Front/Load/proofs.bend as Lp
import ../Front/Load/memo_walk.bend as Mw
import ../Front/Load/tab_all.bend as Ta
import ../Front/Load/memo_base.bend as Mb
import ../Front/Load/index.bend as I
import ../Front/Parse/state.bend as Ps
import ../Front/Emit/kernel.bend as Kr
import ../Front/Emit/state.bend as Es
import ../Front/Emit/laws.bend as La
import ../Front/Emit/solve.bend as Q
import ../Front/Emit/items.bend as Ei
import ../Front/Emit/impl.bend as E
import ../Front/Gate/ask.bend as Ga
import ../Front/Gate/part.bend as Gp
import ../Front/Gate/proofs/part.bend as Gpp
import ../Theory/impl.bend as Th
import ../Compiler/shared/wasm/kit.bend as K
import ../Theory/suggest.bend as Sg
import ../Compiler/Facts/impl.bend as Fx
import ../Solver/Core/laws.bend as CL
import ../Solver/Core/rest.bend as Y
import ../Solver/Core/proofs/solver_check.bend as Ck
import ../Solver/Core/proofs/solver_page.bend as Pg
import ../Solver/Core/proofs/solver_rows.bend as Rw
import ../Solver/Core/proofs/solver_went.bend as Wt
import ../Solver/Core/proofs/solver_found.bend as Sfd
import ../Solver/Core/proofs/ones_edit.bend as Oe
import ../Solver/Program/spec.bend as W
import ../Solver/Program/proofs/once.bend as On
import ../Solver/Program/proofs/whole.bend as Wh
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
  +seen: T.Tab<Bool>,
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
  ih: @s: T.Tab<Bool> -> @f: List<&2, List<&2, U32>> -> @b: List<&2, List<&2, U32>> ->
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
  +seen: T.Tab<Bool>,
  +more: List<&2, List<&2, U32>>,
  +back: List<&2, List<&2, U32>>,
  +path: List<&2, U32>,
  hp: {Rev.Valid(Con{u, rest}, adj, start) == True{} : Bool},
  hm: {All.Rev(more, adj, start) == True{} : Bool},
  hb: {All.Rev(back, adj, start) == True{} : Bool},
  ih: @s: T.Tab<Bool> -> @f: List<&2, List<&2, U32>> -> @b: List<&2, List<&2, U32>> ->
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
      +seen1 = T.Tab.put(Bool, seen, u, True{})
      +e1 = G.Enq.all(G.Adj.get(adj, u), Con{u, rest}, G.Enq{seen1, back})
      +hb1 = enq_all_valid(G.Adj.get(adj, u), u, rest, G.Enq{seen1, back}, adj, start, all_has_refl(G.Adj.get(adj, u)), hp, hb)
      bfs_of_enq(e1, p, adj, start, goal, more, path, hm, hb1, ih, hres)

def bfs_valid(
  fuel: Nat,
  +adj: G.Adj(),
  +start: U32,
  +goal: U32,
  +seen: T.Tab<Bool>,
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
  bfs_valid(n, adj, start, goal, T.Tip{}, [[start]], Nil{}, path, h0, {==}, h)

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

def matches_fresh_of_rep(sk: F.Kept<B.Kept>, +ds: List<&2, Bk.Def>, +fuel: U32, r: Ssp.Kept.Represents(B.Kept, sk, D.Instance{ds, Nil{}})) -> Sp.Solver.MatchesFresh(sk, ds, fuel):
  match sk r:
    case F.Kept{+c, held, st} Tuple{+rc, hst}:
      Tuple{Tuple{rc, hst}, compiled_i_eq(c, D.Instance{ds, Nil{}}, rc)}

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
      gka = Pair.snd({L.Asked.r(a) == L.Fresh(L.Kept.f(k1), roots) : L.Res}, Fs.Kept.Good(L.Asked.k(a)), Fs.kept_asks_as_fresh(k1, roots, gk1))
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

def finish_matches_fresh(
  st: Dm.KeptState,
  +fresh_files: L.Files,
  +final_roots: List<&2, X.Bytes>,
  +fuel: U32,
  hst: State.Good(st, fresh_files)
) -> Sp.AfterEdits.MatchesFresh(st, fresh_files, final_roots, fuel):
  match st hst:
    case Dm.KeptState{+k_end, +ds_end, +open_end, sk_end} Tuple{gk, Tuple{ef, hsk}}:
      +er0 = Pair.fst({L.Asked.r(L.Front.ask(k_end, final_roots)) == L.Fresh(L.Kept.f(k_end), final_roots) : L.Res}, Fs.Kept.Good(L.Asked.k(L.Front.ask(k_end, final_roots))), Fs.kept_asks_as_fresh(k_end, final_roots, gk))
      +er = Equal.trans(L.Res, L.Asked.r(L.Front.ask(k_end, final_roots)), L.Fresh(L.Kept.f(k_end), final_roots), L.Fresh(fresh_files, final_roots),
        er0, Equal.cong(L.Files, L.Res, x => L.Fresh(x, final_roots), L.Kept.f(k_end), fresh_files, ef))
      Tuple{er, emit_matches_fresh(Dm.Load.emit(L.Asked.r(L.Front.ask(k_end, final_roots)), False{}, True{}, None{}), ds_end, open_end, sk_end, fuel, hsk)}

def Sp.kept_check_equals_fresh_after_edits(bundle, es, final_roots, fuel):
  +k0 = Dm.Kept.no_host(L.Kept.first(bundle))
  +f0 = L.Kept.f(k0)
  with_replay(es, Dm.KeptState{k0, Nil{}, Nil{}, None{}}, fuel, f0, Tuple{Unit{}, Tuple{{==}, Unit{}}},
    st1 => Sp.AfterEdits.MatchesFresh(st1, Dm.Files.apply_edits(es, f0), final_roots, fuel),
    st1 => hst1 => finish_matches_fresh(st1, Dm.Files.apply_edits(es, f0), final_roots, fuel, hst1))

# Proofs of check_all_found_is_good
# =================================

# The memo of the reach that the graph commands keep
# --------------------------------------------------

def fill_walk(w: G.Fill) -> R.Walk:
  match w:
    case G.Fill{seen, _, texts, todo, edges}:
      R.Walk{seen, texts, todo, edges}

def fill_visit(+i: U32, r: Maybe<&2, R.Ref>, m: Maybe<&2, R.Scan>, w: G.Fill, +d: R.Decls(), +fs: Nm.Trie<X.Pack>) -> {fill_walk(G.Fill.visit(i, r, m, w, d, fs)) == R.Walk.visit(i, r, m, fill_walk(w), d, fs) : R.Walk}:
  match r m w:
    case Some{R.Ref{_, _, _, _}} Some{R.Scan{_, _, _, _, _}} G.Fill{_, _, _, _, _}:
      {==}
    case Some{R.Ref{_, _, _, _}} None{} G.Fill{_, _, _, _, _}:
      {==}
    case None{} Some{R.Scan{_, _, _, _, _}} G.Fill{_, _, _, _, _}:
      {==}
    case None{} None{} G.Fill{_, _, _, _, _}:
      {==}

def fill_step(em: Maybe<&2, List<&2, U32>>, +i: U32, w: G.Fill, +b: R.Known, +files: T.Tab<R.Scan>, +fs: Nm.Trie<X.Pack>) -> {fill_walk(G.Fill.step(em, i, w, b, files, fs)) == R.Walk.step(em, i, fill_walk(w), b, files, fs) : R.Walk}:
  match em w:
    case Some{_} G.Fill{_, _, _, _, _}:
      {==}
    case None{} G.Fill{seen, order, texts, todo, edges}:
      +r = R.Known.ref(b, i)
      fill_visit(i, r, R.Ref.file(r, files), G.Fill{seen, order, texts, todo, edges}, R.Known.decls(b), fs)

def fill_at(met: Bool, +i: U32, w: G.Fill, +b: R.Known, +files: T.Tab<R.Scan>, +fs: Nm.Trie<X.Pack>) -> {fill_walk(G.Fill.at(met, i, w, b, files, fs)) == R.Walk.at(met, i, fill_walk(w), b, files, fs) : R.Walk}:
  match met w:
    case True{} G.Fill{_, _, _, _, _}:
      {==}
    case False{} G.Fill{seen, order, texts, todo, +edges}:
      fill_step(T.Tab.get(List<&2, U32>, edges, i), i, G.Fill{T.Tab.put(Bool, seen, i, True{}), Con{i, order}, texts, todo, edges}, b, files, fs)

def fill_go(n: Nat, w: G.Fill, +b: R.Known, +files: T.Tab<R.Scan>, +fs: Nm.Trie<X.Pack>) -> {fill_walk(G.Fill.go(n, w, b, files, fs)) == R.Walk.go(n, fill_walk(w), b, files, fs) : R.Walk}:
  match n w:
    case 0n G.Fill{_, _, _, _, _}:
      {==}
    case 1n+_ G.Fill{_, _, _, Nil{}, _}:
      {==}
    case 1n+p G.Fill{+seen, +order, +texts, Con{+i, +rest}, +edges}:
      +met = G.Tab.has(seen, i)
      +w0 : G.Fill = G.Fill{seen, order, texts, rest, edges}
      Equal.trans(R.Walk, fill_walk(G.Fill.go(p, G.Fill.at(met, i, w0, b, files, fs), b, files, fs)), R.Walk.go(p, fill_walk(G.Fill.at(met, i, w0, b, files, fs)), b, files, fs), R.Walk.go(p, R.Walk.at(met, i, R.Walk{seen, texts, rest, edges}, b, files, fs), b, files, fs),
        fill_go(p, G.Fill.at(met, i, w0, b, files, fs), b, files, fs),
        Equal.cong(R.Walk, R.Walk, z => R.Walk.go(p, z, b, files, fs), fill_walk(G.Fill.at(met, i, w0, b, files, fs)), R.Walk.at(met, i, R.Walk{seen, texts, rest, edges}, b, files, fs), fill_at(met, i, w0, b, files, fs)))

# the edges of a memo are the ones of the walk, when the walk of the memo of the files can be taken
def At.Edges(ok: Bool, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +edges: T.Tab<List<&2, U32>>) -> Data:
  match ok:
    case True{}:
      {Mw.Edges.ok(m0, all, edges) == True{} : Bool}
    case False{}:
      Unit

def At(m: R.Memo, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>) -> Data:
  match m:
    case R.Memo{b, files, fs, edges}:
      Sigma<&2, &2, {R.Memo{b, files, fs, T.Tip{}} == R.Memo.of(L.Steps.scans(ss)) : R.Memo}, _ =>
        At.Edges(R.Memo.ok(R.Memo.of(L.Steps.scans(ss))), R.Memo.of(L.Steps.scans(ss)), all, edges)>

def at_edges(ok: Bool, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +edges: T.Tab<List<&2, U32>>, h: {Mw.Edges.ok(m0, all, edges) == True{} : Bool}) -> At.Edges(ok, m0, all, edges):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def at_of(+ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>) -> At(R.Memo.of(L.Steps.scans(ss)), ss, all):
  Tuple{{==}, at_edges(R.Memo.ok(R.Memo.of(L.Steps.scans(ss))), R.Memo.of(L.Steps.scans(ss)), all, T.Tip{}, {==})}

def both_b(-A: Data, -B: Data, x: Ta.Both<A, B>) -> B:
  match x:
    case Ta.Both{_, b}:
      b

def at_walk(ok: Bool, +n: Nat, +fs: List<&2, R.Scan>, +eb: {R.Memo.ok(R.Memo.of(fs)) == ok : Bool}, +all: Nm.Trie<X.Pack>, +roots: List<&2, U32>, +edges: T.Tab<List<&2, U32>>, h: At.Edges(ok, R.Memo.of(fs), all, edges))
  -> At.Edges(ok, R.Memo.of(fs), all, Mw.Walk.edges_tab(R.Walk.go(n, R.Walk{T.Tip{}, T.Tip{}, roots, edges}, Mw.Memo.b(R.Memo.of(fs)), Mw.Memo.files(R.Memo.of(fs)), all))):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      +w : R.Walk = R.Walk{T.Tip{}, T.Tip{}, roots, edges}
      +he : {Mw.Edges.ok(R.Memo.of(fs), all, edges) == True{} : Bool} = h
      both_b({Mw.Walk.seen(R.Walk.go(n, w, Mw.Memo.b(R.Memo.of(fs)), Mw.Memo.files(R.Memo.of(fs)), all)) == Mw.Walk.seen(R.Walk.go(n, w, Mw.Memo.b(R.Memo.of(fs)), Mw.Memo.files(R.Memo.of(fs)), all)) : T.Tab<Bool>},
        {Mw.Edges.ok(R.Memo.of(fs), all, Mw.Walk.edges_tab(R.Walk.go(n, w, Mw.Memo.b(R.Memo.of(fs)), Mw.Memo.files(R.Memo.of(fs)), all))) == True{} : Bool},
        Mw.walk.sim.go(n, fs, Mb.memo.ok.files(fs, eb), all, w, w, {==}, {==}, {==}, he, {==}, he))

def filled_m(f: G.Filled) -> R.Memo:
  match f:
    case G.Filled{m, _, _}:
      m

def done_m(w: G.Fill, +b: R.Known, +files: T.Tab<R.Scan>, +fs: List<&2, R.Scan>) -> {filled_m(G.Fill.done(w, b, files, fs)) == R.Memo{b, files, fs, Mw.Walk.edges_tab(fill_walk(w))} : R.Memo}:
  match w:
    case G.Fill{_, _, _, _, _}:
      {==}

def at_fill(m: R.Memo, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, +roots: List<&2, U32>, h: At(m, ss, all)) -> At(filled_m(G.Memo.fill_ids(m, all, roots)), ss, all):
  match m:
    case R.Memo{+b, +files, +fs, +edges}:
      (+e, he) = h
      +n = G.Graph.fuel()
      +fs0 = L.Steps.scans(ss)
      +m0 = R.Memo.of(fs0)
      +w : G.Fill = G.Fill{T.Tip{}, Nil{}, T.Tip{}, roots, edges}
      +eb : {b == Mw.Memo.b(m0) : R.Known} = Equal.cong(R.Memo, R.Known, z => Mw.Memo.b(z), R.Memo{b, files, fs, T.Tip{}}, m0, e)
      +ef : {files == Mw.Memo.files(m0) : T.Tab<R.Scan>} = Equal.cong(R.Memo, T.Tab<R.Scan>, z => Mw.Memo.files(z), R.Memo{b, files, fs, T.Tip{}}, m0, e)
      %Equal.sym(R.Memo, filled_m(G.Fill.done(G.Fill.go(n, w, b, files, all), b, files, fs)), R.Memo{b, files, fs, Mw.Walk.edges_tab(fill_walk(G.Fill.go(n, w, b, files, all)))}, done_m(G.Fill.go(n, w, b, files, all), b, files, fs)) : At(_, ss, all)
      %Equal.sym(R.Walk, fill_walk(G.Fill.go(n, w, b, files, all)), R.Walk.go(n, R.Walk{T.Tip{}, T.Tip{}, roots, edges}, b, files, all), fill_go(n, w, b, files, all)) : At(R.Memo{b, files, fs, Mw.Walk.edges_tab(_)}, ss, all)
      Tuple{e,
        (%Equal.sym(R.Known, b, Mw.Memo.b(m0), eb) : At.Edges(R.Memo.ok(m0), m0, all, Mw.Walk.edges_tab(R.Walk.go(n, R.Walk{T.Tip{}, T.Tip{}, roots, edges}, _, files, all)))
         %Equal.sym(T.Tab<R.Scan>, files, Mw.Memo.files(m0), ef) : At.Edges(R.Memo.ok(m0), m0, all, Mw.Walk.edges_tab(R.Walk.go(n, R.Walk{T.Tip{}, T.Tip{}, roots, edges}, Mw.Memo.b(m0), _, all)))
         at_walk(R.Memo.ok(m0), n, fs0, {==}, all, roots, edges, he))}

# The kept front: its memo, also before the first parse, is one of the files that it has
# -------------------------------------------------------------------------------------

def Held.At(me: Maybe<&2, R.Memo>, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>) -> Data:
  match me:
    case None{}:
      Unit
    case Some{m}:
      Sigma<&2, &2, {R.Memo.ok(m) == True{} : Bool}, _ => At(m, ss, all)>

def KG.lazy(o: Maybe<&2, List<&2, L.Step>>, +m: R.Memo, +all: Nm.Trie<X.Pack>) -> Data:
  match o:
    case None{}:
      Empty
    case Some{ss}:
      Held.At(Some{m}, ss, all)

def KG.at(ss: Maybe<&2, List<&2, L.Step>>, me: Maybe<&2, R.Memo>, +o: Maybe<&2, List<&2, L.Step>>, +all: Nm.Trie<X.Pack>) -> Data:
  match ss me:
    case Some{+s} m:
      Sigma<&2, &2, {o == Some{s} : Maybe<&2, List<&2, L.Step>>}, _ => Held.At(m, s, all)>
    case None{} None{}:
      Unit
    case None{} Some{m}:
      KG.lazy(o, m, all)

def KG(k: L.Kept) -> Data:
  match k:
    case L.Kept{+f, ss, me}:
      KG.at(ss, me, L.Files.scans(f), L.Files.all(f))

def me_good(m: R.Memo, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, g: Fs.Memo.Good(Some{m}, ss, all)) -> Held.At(Some{m}, ss, all):
  match m:
    case R.Memo{+b, +files, +fs, +edges}:
      (+hmok, (+hmeq, he)) = g
      +m0 = R.Memo.of(L.Steps.scans(ss))
      Tuple{hmok, Tuple{hmeq, at_edges(R.Memo.ok(m0), m0, all, edges, Mw.edges.ok.of_good(m0, all, edges, he))}}

def me_of_good(me: Maybe<&2, R.Memo>, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, g: Fs.Memo.Good(me, ss, all)) -> Held.At(me, ss, all):
  match me:
    case None{}:
      Unit{}
    case Some{m}:
      me_good(m, ss, all, g)

def at_edges_get(ok: Bool, +m0: R.Memo, +all: Nm.Trie<X.Pack>, +edges: T.Tab<List<&2, U32>>, e: {ok == True{} : Bool}, h: At.Edges(ok, m0, all, edges)) -> {Mw.Edges.ok(m0, all, edges) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      false_eq_true({Mw.Edges.ok(m0, all, edges) == True{} : Bool}, e)

def me_to_good(me: Maybe<&2, R.Memo>, +ss: List<&2, L.Step>, +all: Nm.Trie<X.Pack>, h: Held.At(me, ss, all)) -> Fs.Memo.Good(me, ss, all):
  match me:
    case None{}:
      Unit{}
    case Some{R.Memo{+b, +files, +fs, +edges}}:
      (+hmok, (+e, he)) = h
      +m0 = R.Memo.of(L.Steps.scans(ss))
      +ok0 : {R.Memo.ok(m0) == True{} : Bool} = (%e : {R.Memo.ok(_) == True{} : Bool}; hmok)
      +hw = at_edges_get(R.Memo.ok(m0), m0, all, edges, ok0, he)
      Tuple{hmok, Tuple{e, +i => Mw.edges.ok.to_good(m0, all, edges, hw, i)}}

def some_steps(+a: List<&2, L.Step>, +b: List<&2, L.Step>, h: {Some{a} == Some{b} : Maybe<&2, List<&2, L.Step>>}) -> {a == b : List<&2, L.Step>}:
  some_inj(List<&2, L.Step>, a, b, h)

# the kept front of files that parse is good as the front's law wants it
def kg_to_fs(+f: L.Files, +ss: List<&2, L.Step>, +me: Maybe<&2, R.Memo>, h: KG(L.Kept{f, Some{ss}, me})) -> Fs.Kept.Good(L.Kept{f, Some{ss}, me}):
  (+es, hm) = h
  Tuple{es, me_to_good(me, ss, L.Files.all(f), hm)}

def kg_of_fs(+f: L.Files, +ss: List<&2, L.Step>, +me: Maybe<&2, R.Memo>, g: Fs.Kept.Good(L.Kept{f, Some{ss}, me})) -> KG(L.Kept{f, Some{ss}, me}):
  (+es, hm) = g
  Tuple{es, me_of_good(me, ss, L.Files.all(f), hm)}

def kg_at(+f: L.Files, +ss: List<&2, L.Step>, x: R.Reached, g: Fs.Kept.Good(L.Asked.k(L.Ask.at(f, ss, x)))) -> KG(L.Asked.k(L.Ask.at(f, ss, x))):
  match x:
    case R.Reached{_, +m}:
      kg_of_fs(f, ss, Bool.pick(Maybe<&2, R.Memo>, R.Memo.ok(m), Some{m}, None{}), g)

def kg_with_ask(o: Maybe<&2, List<&2, L.Step>>, +f: L.Files, +roots: List<&2, X.Bytes>, g: Fs.Kept.Good(L.Asked.k(L.Ask.with(o, None{}, f, roots)))) -> KG(L.Asked.k(L.Ask.with(o, None{}, f, roots))):
  match o:
    case Some{+ss}:
      kg_at(f, ss, R.Reach.with(L.Memo.or(None{}, ss), L.Files.all(f), roots), g)
    case None{}:
      Unit{}

def Asked.Good(a: L.Asked, +f: L.Files, +roots: List<&2, X.Bytes>) -> Type:
  Sigma<{L.Asked.r(a) == L.Fresh(f, roots) : L.Res}, _ => KG(L.Asked.k(a))>

def ask_full(+f: L.Files, +ss: List<&2, L.Step>, +me: Maybe<&2, R.Memo>, +roots: List<&2, X.Bytes>,
  p: {L.Asked.r(L.Front.ask(L.Kept{f, Some{ss}, me}, roots)) == L.Fresh(f, roots) : L.Res} & Fs.Kept.Good(L.Asked.k(L.Front.ask(L.Kept{f, Some{ss}, me}, roots))))
  -> Asked.Good(L.Front.ask(L.Kept{f, Some{ss}, me}, roots), f, roots):
  (er, g) = p
  Tuple{er, kg_at(f, ss, R.Reach.with(L.Memo.or(me, ss), L.Files.all(f), roots), g)}

def ask_none(+f: L.Files, +roots: List<&2, X.Bytes>,
  p: {L.Asked.r(L.Front.ask(L.Kept{f, None{}, None{}}, roots)) == L.Fresh(f, roots) : L.Res} & Fs.Kept.Good(L.Asked.k(L.Front.ask(L.Kept{f, None{}, None{}}, roots))))
  -> Asked.Good(L.Front.ask(L.Kept{f, None{}, None{}}, roots), f, roots):
  (er, g) = p
  Tuple{er, kg_with_ask(L.Files.scans(f), f, roots, g)}

def ask_kg(k: L.Kept, +roots: List<&2, X.Bytes>, h: KG(k)) -> Asked.Good(L.Front.ask(k, roots), L.Kept.f(k), roots):
  match k:
    case L.Kept{+f, Some{+ss}, +me}:
      ask_full(f, ss, me, roots, Fs.kept_asks_as_fresh(L.Kept{f, Some{ss}, me}, roots, kg_to_fs(f, ss, me, h)))
    case L.Kept{+f, None{}, _}:
      ask_none(f, roots, Fs.kept_asks_as_fresh(L.Kept{f, None{}, None{}}, roots, Unit{}))

# an edit keeps the front good
def kg_edit_some(same: Bool, +g1: L.Files, +ss: List<&2, L.Step>, me: Maybe<&2, R.Memo>, +path: X.Bytes, +x: L.Fix, g: Fs.Kept.Good(L.Kept{g1, L.Steps.edit(Some{ss}, same, path, x), L.Memo.edit(me, same, path, x)})) -> KG(L.Kept{g1, L.Steps.edit(Some{ss}, same, path, x), L.Memo.edit(me, same, path, x)}):
  match same me:
    case True{} None{}:
      kg_of_fs(g1, L.Steps.with(ss, path, L.Fix.xs(x)), None{}, g)
    case True{} Some{+m}:
      kg_of_fs(g1, L.Steps.with(ss, path, L.Fix.xs(x)), R.Memo.edit(m, path, L.Fix.xs(x)), g)
    case False{} None{}:
      Unit{}
    case False{} Some{_}:
      Unit{}

def kg_lazy_memo(mm: Maybe<&2, R.Memo>, +g1: L.Files, +ss: List<&2, L.Step>, g: Fs.Kept.Good(L.Kept{g1, Some{ss}, mm})) -> KG(L.Kept{g1, None{}, mm}):
  match mm:
    case None{}:
      Unit{}
    case Some{+m}:
      (+es, hm) = g
      +h = me_good(m, ss, L.Files.all(g1), hm)
      %Equal.sym(Maybe<&2, List<&2, L.Step>>, L.Files.scans(g1), Some{ss}, es) : KG.lazy(_, m, L.Files.all(g1))
      h

def kg_edit_lazy(same: Bool, +g1: L.Files, +ss: List<&2, L.Step>, +m: R.Memo, +path: X.Bytes, +x: L.Fix, g: Fs.Kept.Good(L.Kept{g1, L.Steps.edit(Some{ss}, same, path, x), L.Memo.edit(Some{m}, same, path, x)})) -> KG(L.Kept{g1, L.Steps.edit(None{}, same, path, x), L.Memo.edit(Some{m}, same, path, x)}):
  match same:
    case True{}:
      kg_lazy_memo(R.Memo.edit(m, path, L.Fix.xs(x)), g1, L.Steps.with(ss, path, L.Fix.xs(x)), g)
    case False{}:
      Unit{}

def kg_edit_none(same: Bool, +g1: L.Files, +path: X.Bytes, +x: L.Fix) -> KG(L.Kept{g1, L.Steps.edit(None{}, same, path, x), L.Memo.edit(None{}, same, path, x)}):
  match same:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def kg_virtual(o: Maybe<&2, List<&2, L.Step>>, +f: L.Files, +m: R.Memo, +e: {L.Files.scans(f) == o : Maybe<&2, List<&2, L.Step>>}, h: KG.lazy(o, m, L.Files.all(f)), +path: X.Bytes, +bs: X.Bytes) -> KG(L.Kept.edit(L.Kept{f, None{}, Some{m}}, path, bs)):
  match o:
    case None{}:
      Empty.absurd(KG(L.Kept.edit(L.Kept{f, None{}, Some{m}}, path, bs)), h)
    case Some{+ss}:
      +x = L.Fix.of(bs)
      +had = Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, L.Files.all(f)))
      +same = Bool.and(had, L.Fix.same(Nm.Trie.get(L.Fix, path, L.Files.fixes(f)), x))
      g = Fs.an_edit_is_good(L.Kept{f, Some{ss}, Some{m}}, kg_to_fs(f, ss, Some{m}, Tuple{e, h}), path, bs)
      kg_edit_lazy(same, L.Files.set(f, path, bs, x), ss, m, path, x, g)

def kg_edit(k: L.Kept, +path: X.Bytes, +bs: X.Bytes, h: KG(k)) -> KG(L.Kept.edit(k, path, bs)):
  match k:
    case L.Kept{+f, Some{+ss}, +me}:
      +x = L.Fix.of(bs)
      +had = Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, L.Files.all(f)))
      +same = Bool.and(had, L.Fix.same(Nm.Trie.get(L.Fix, path, L.Files.fixes(f)), x))
      g = Fs.an_edit_is_good(L.Kept{f, Some{ss}, me}, kg_to_fs(f, ss, me, h), path, bs)
      kg_edit_some(same, L.Files.set(f, path, bs, x), ss, me, path, x, g)
    case L.Kept{+f, None{}, None{}}:
      +x = L.Fix.of(bs)
      +had = Maybe.is_some(&2, X.Pack, Nm.Trie.get(X.Pack, path, L.Files.all(f)))
      +same = Bool.and(had, L.Fix.same(Nm.Trie.get(L.Fix, path, L.Files.fixes(f)), x))
      kg_edit_none(same, L.Files.set(f, path, bs, x), path, x)
    case L.Kept{+f, None{}, Some{+m}}:
      kg_virtual(L.Files.scans(f), f, m, {==}, h, path, bs)

def kg_plain(b: Bool, +k: L.Kept, +path: X.Bytes, +bs: X.Bytes, h: KG(k)) -> KG(Bool.pick(Unit -> L.Kept, b, u => k, u => L.Kept.edit(k, path, bs))(Unit{})):
  match b:
    case True{}:
      h
    case False{}:
      kg_edit(k, path, bs, h)

def plain_f(b: Bool, +k: L.Kept, +f: L.Files, +path: X.Bytes, +bs: X.Bytes, ef: {L.Kept.f(k) == f : L.Files})
  -> {L.Kept.f(Bool.pick(Unit -> L.Kept, b, u => k, u => L.Kept.edit(k, path, bs))(Unit{})) == L.Kept.f(Bool.pick(Unit -> L.Kept, b, u => L.Kept{f, None{}, None{}}, u => L.Kept.edit(L.Kept{f, None{}, None{}}, path, bs))(Unit{})) : L.Files}:
  match b:
    case True{}:
      ef
    case False{}:
      edit_f_eq(k, f, path, bs, ef)

# the memo that a graph command starts from is one of the files
def Info(+f: L.Files, +m: R.Memo) -> Data:
  Sigma<&2, &2, List<&2, L.Step>, ss => Sigma<&2, &2, {L.Files.scans(f) == Some{ss} : Maybe<&2, List<&2, L.Step>>}, _ => At(m, ss, L.Files.all(f))>>

def Ensured(mm: Maybe<&2, R.Memo>, +f: L.Files) -> Data:
  match mm:
    case None{}:
      Unit
    case Some{m}:
      Info(f, m)

def info_lazy(o: Maybe<&2, List<&2, L.Step>>, +f: L.Files, +m: R.Memo, +e: {L.Files.scans(f) == o : Maybe<&2, List<&2, L.Step>>}, h: KG.lazy(o, m, L.Files.all(f))) -> Info(f, m):
  match o:
    case None{}:
      Empty.absurd(Info(f, m), h)
    case Some{+ss}:
      (_, a) = h
      Tuple{ss, Tuple{e, a}}

def info_scans(o: Maybe<&2, List<&2, L.Step>>, +f: L.Files, +e: {L.Files.scans(f) == o : Maybe<&2, List<&2, L.Step>>}) -> Ensured(Maybe.map(&2, List<&2, L.Step>, R.Memo, ss => R.Memo.of(L.Steps.scans(ss)), o), f):
  match o:
    case None{}:
      Unit{}
    case Some{+ss}:
      Tuple{ss, Tuple{e, at_of(ss, L.Files.all(f))}}

def ensured(k: L.Kept, h: KG(k)) -> Ensured(G.Memo.ensure(k), L.Kept.f(k)):
  match k:
    case L.Kept{+f, Some{+ss}, Some{+m}}:
      (+es, (_, a)) = h
      Tuple{ss, Tuple{es, a}}
    case L.Kept{+f, None{}, Some{+m}}:
      info_lazy(L.Files.scans(f), f, m, {==}, h)
    case L.Kept{+f, Some{+ss}, None{}}:
      (+es, _) = h
      Tuple{ss, Tuple{es, at_of(ss, L.Files.all(f))}}
    case L.Kept{+f, None{}, None{}}:
      info_scans(L.Files.scans(f), f, {==})

def kg_keep(ok: Bool, +ss: Maybe<&2, List<&2, L.Step>>, +me: Maybe<&2, R.Memo>, +f: L.Files, +m: R.Memo, +eb: {R.Memo.ok(m) == ok : Bool}, i: Info(f, m), h: KG.at(ss, me, L.Files.scans(f), L.Files.all(f)))
  -> KG.at(ss, Bool.pick(Maybe<&2, R.Memo>, ok, Some{m}, me), L.Files.scans(f), L.Files.all(f)):
  match ok ss:
    case False{} _:
      h
    case True{} Some{+s}:
      (+s1, (+es1, a)) = i
      (+es, _) = h
      +esame : {s1 == s : List<&2, L.Step>} = some_steps(s1, s, Equal.trans(Maybe<&2, List<&2, L.Step>>, Some{s1}, L.Files.scans(f), Some{s}, Equal.sym(Maybe<&2, List<&2, L.Step>>, L.Files.scans(f), Some{s1}, es1), es))
      Tuple{es, Tuple{eb, (%esame : At(m, _, L.Files.all(f)); a)}}
    case True{} None{}:
      (+s1, (+es1, a)) = i
      %Equal.sym(Maybe<&2, List<&2, L.Step>>, L.Files.scans(f), Some{s1}, es1) : KG.lazy(_, m, L.Files.all(f))
      Tuple{eb, a}

# a graph command keeps the front good
def kg_with(k: L.Kept, +m: R.Memo, i: Info(L.Kept.f(k), m), h: KG(k)) -> KG(G.Memo.with(k, m)):
  match k:
    case L.Kept{+f, +ss, +me}:
      kg_keep(R.Memo.ok(m), ss, me, f, m, {==}, i, h)

def with_f(k: L.Kept, +m: R.Memo) -> {L.Kept.f(G.Memo.with(k, m)) == L.Kept.f(k) : L.Files}:
  match k:
    case L.Kept{_, _, _}:
      {==}

def info_fill(+f: L.Files, +m: R.Memo, +roots: List<&2, U32>, i: Info(f, m)) -> Info(f, filled_m(G.Memo.fill_ids(m, L.Files.all(f), roots))):
  (+ss, (+es, a)) = i
  Tuple{ss, Tuple{es, at_fill(m, ss, L.Files.all(f), roots, a)}}

# The page that a check asks for
# ------------------------------

# a done page answers each question of the batch, from the compiled instance c of the instance i
def Full(+i: D.Instance, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, page: V.Page) -> Data:
  Sigma<&2, &2, V.Compiled, c => Sigma<&2, &2, Ssp.Represents(c, i), _ => Sigma<&2, &2, {page == V.Page{0n, V.Says.of(m, batch, c, room)} : V.Page}, _ =>
    {D.Questions.drop(m, batch) == Nil{} : List<&2, D.Question>}>>>

def Full.at(done: Bool, +i: D.Instance, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, page: V.Page) -> Data:
  match done:
    case True{}:
      Full(i, batch, m, room, page)
    case False{}:
      Unit

# the session starts again from the first question
def Reset(-X: Type, s: F.Session<X>, +batch: List<&2, D.Question>) -> Data:
  match s:
    case F.Session{v, _, _}:
      Sigma<&2, &2, V.Compiled, c => {v == V.Session{c, batch, batch, 0n, True{}} : V.Session}>

def Reset.at(done: Bool, -X: Type, s: F.Session<X>, +batch: List<&2, D.Question>) -> Data:
  match done:
    case True{}:
      Reset(X, s, batch)
    case False{}:
      Unit

def Serves(s: F.Session<B.Kept>, +i: D.Instance, +batch: List<&2, D.Question>) -> Type:
  Ssp.Session.Serves(B.Kept, s, i, batch, Contract.ImpliedVerdict.Nothing{})

# what a page and the session after it are
def Paged(+i: D.Instance, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, page: V.Page, sess: F.Session<B.Kept>, +done: Bool) -> Type:
  Sigma<Serves(sess, i, batch), _ => Sigma<&1, &1, Full.at(done, i, batch, m, room, page), _ => Reset.at(done, B.Kept, sess, batch)>>

def Then(-R: Pg.Solved(B.Kept) -> Type, +i: D.Instance, +batch: List<&2, D.Question>, +m: Nat, +room: Bool) -> Type:
  @page: V.Page -> @sess: F.Session<B.Kept> -> @left: U32 -> @done: Bool -> Paged(i, batch, m, room, page, sess, done) -> R(Contract.Solved{page, sess, left, done})

def nil_qs(qs: List<&2, D.Question>) -> Bool:
  match qs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil_qs_eq(qs: List<&2, D.Question>, h: {nil_qs(qs) == True{} : Bool}) -> {qs == Nil{} : List<&2, D.Question>}:
  match qs:
    case Nil{}:
      {==}
    case Con{q, r}:
      false_eq_true({Con{q, r} == Nil{} : List<&2, D.Question>}, h)

# the page that the session gives, when rest are the questions after it
def page_rest(rest: List<&2, D.Question>, +c: V.Compiled, held: Pg.Held(B.Kept), +batch: List<&2, D.Question>, +m: Nat, +room: Bool, +again: Bool, +fuel: U32, st: V.Stay, +i: D.Instance, +r: Ssp.Represents(c, i), hs: Ssp.Stay.Part<st, i>,
  er: {rest == D.Questions.drop(m, batch) : List<&2, D.Question>}, ha: {Bool.or(Bool.not(again), nil_qs(rest)) == True{} : Bool}, -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, m, room))
  -> R(F.Solved.held(B.Kept, V.Session.of(rest, c, batch, m, again, V.Page{0n, V.Says.of(m, batch, c, room)}, fuel), held, st)):
  match rest:
    case Nil{}:
      k(V.Page{0n, V.Says.of(m, batch, c, room)}, F.Session{V.Session{c, batch, batch, 0n, True{}}, held, st}, fuel, True{},
        Tuple{Tuple{Ssp.Serves.Of{r, {==}, Equal.sym(List<&2, D.Question>, D.Questions.drop(0n, batch), batch, Pg.drop_zero(batch))}, hs},
          Tuple{Tuple{c, Tuple{r, Tuple{{==}, Equal.sym(List<&2, D.Question>, Nil{}, D.Questions.drop(m, batch), er)}}}, Tuple{c, {==}}}})
    case Con{+q, +more}:
      match again:
        case True{}:
          false_eq_true(R(F.Solved.held(B.Kept, V.Session.of(Con{q, more}, c, batch, m, True{}, V.Page{0n, V.Says.of(m, batch, c, room)}, fuel), held, st)), ha)
        case False{}:
          k(V.Page{0n, V.Says.of(m, batch, c, room)}, F.Session{V.Session{c, batch, Con{q, more}, m, False{}}, held, st}, fuel, False{},
            Tuple{Tuple{Ssp.Serves.Of{r, {==}, er}, hs}, Tuple{Unit{}, Unit{}}})

def page_seen(-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Ssp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

def page_paid_full(z: V.Paid & V.Stay, -held: Pg.Held(B.Kept), +i: D.Instance, +batch: List<&2, D.Question>, +c: V.Compiled, +again: Bool, +fuel: U32, +a: U32, +w: U32, +x: U32, +y: U32,
  hw: Rw.Ran.Ok(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, c, fuel, held, batch, again, z),
  ha: {Bool.or(Bool.not(again), nil_qs(D.Questions.drop(U32.to_nat(a), batch))) == True{} : Bool},
  -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))))
  -> R(F.Solver.page.paid(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, z, held, U32.to_nat(a), Bool.not(U32.is_zero(w)), batch, batch, 0n, again)):
  match z hw:
    case Tuple{V.Paid{+c1, +f1}, st} Tuple{wk, hs}:
      +l : Contract.Limits = Contract.Limits{a, w, x, y}
      wk(u => R(Pg.After(B.Kept, u, batch, batch, 0n, again, l, st)),
        +c2 => held2 => +fuel2 => more => went => Pg.after(B.Kept, c2, held2, fuel2, more, batch, batch, 0n, again, l, st, R,
          page_rest(D.Questions.drop(U32.to_nat(a), batch), Pg.Seen(c2, batch, l), held2, batch, U32.to_nat(a), Bool.not(U32.is_zero(w)), again, fuel2, st, i,
            page_seen(i, c, fuel, Pg.Seen(c2, batch, l), fuel2, Wt.look(i, c, fuel, l, batch, c2, fuel2, went)), hs, {==}, ha, R, k)))

# R holds of the page of a session at the first question, when it holds of each page that says what Paged says
def page_full(+c: V.Compiled, held: Pg.Held(B.Kept), +batch: List<&2, D.Question>, +again: Bool, st: V.Stay, +i: D.Instance, +r: Ssp.Represents(c, i), hs: Ssp.Stay.Part<st, i>, +fuel: U32, +a: U32, +w: U32, +x: U32, +y: U32,
  ha: {Bool.or(Bool.not(again), nil_qs(D.Questions.drop(U32.to_nat(a), batch))) == True{} : Bool},
  -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))))
  -> R(Dm.Check.page(F.Session{V.Session{c, batch, batch, 0n, again}, held, st}, fuel, Contract.Limits{a, w, x, y})):
  Wt.went(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, c, fuel, batch, held, again, st, r, hs,
    z => R(F.Solver.page.paid(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, z, held, U32.to_nat(a), Bool.not(U32.is_zero(w)), batch, batch, 0n, again)),
    z => hw => page_paid_full(z, held, i, batch, c, again, fuel, a, w, x, y, hw, ha, R, k))

def session_c(v: V.Session) -> V.Compiled:
  match v:
    case V.Session{c, _, _, _, _}:
      c

def serves_rep(v: V.Session, +c: V.Compiled, +i: D.Instance, +batch: List<&2, D.Question>, ev: {v == V.Session{c, batch, batch, 0n, True{}} : V.Session}, sv: Ssp.Serves(v, i, batch, Contract.ImpliedVerdict.Nothing{})) -> Ssp.Represents(c, i):
  match v sv:
    case V.Session{+c0, +asked, +left, +next, +again} Ssp.Serves.Of{r, _, _}:
      +ec : {c0 == c : V.Compiled} = Equal.cong(V.Session, V.Compiled, z => session_c(z), V.Session{c0, asked, left, next, again}, V.Session{c, batch, batch, 0n, True{}}, ev)
      (%ec : Ssp.Represents(_, i); r)

def again_page(sess: F.Session<B.Kept>, +batch: List<&2, D.Question>, +i: D.Instance, +fuel: U32, +a: U32, +w: U32,
  serves: Serves(sess, i, batch), reset: Reset(B.Kept, sess, batch), enil: {D.Questions.drop(U32.to_nat(a), batch) == Nil{} : List<&2, D.Question>},
  -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))))
  -> R(Dm.Check.page(sess, fuel, Contract.Limits{a, w, 0, 0})):
  match sess serves reset:
    case F.Session{v, held, st} Tuple{sv, hs} Tuple{+c, +ev}:
      +r : Ssp.Represents(c, i) = serves_rep(v, c, i, batch, ev, sv)
      %Equal.sym(V.Session, v, V.Session{c, batch, batch, 0n, True{}}, ev) : R(Dm.Check.page(F.Session{_, held, st}, fuel, Contract.Limits{a, w, 0, 0}))
      page_full(c, held, batch, True{}, st, i, r, hs, fuel, a, w, 0, 0, (%Equal.sym(List<&2, D.Question>, D.Questions.drop(U32.to_nat(a), batch), Nil{}, enil) : {nil_qs(_) == True{} : Bool}; {==}), R, k)

def full_nil(+i: D.Instance, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, page: V.Page, h: Full(i, batch, m, room, page)) -> {D.Questions.drop(m, batch) == Nil{} : List<&2, D.Question>}:
  (_, (_, (_, e))) = h
  e

def full_done(done: Bool, +i: D.Instance, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, page: V.Page, hd: {done == True{} : Bool}, h: Full.at(done, i, batch, m, room, page)) -> Full(i, batch, m, room, page):
  match done:
    case True{}:
      h
    case False{}:
      false_eq_true(Full(i, batch, m, room, page), hd)

def reset_done(done: Bool, -X: Type, -sess: F.Session<X>, +batch: List<&2, D.Question>, hd: {done == True{} : Bool}, h: Reset.at(done, X, sess, batch)) -> Reset(X, sess, batch):
  match done:
    case True{}:
      h
    case False{}:
      false_eq_true(Reset(X, sess, batch), hd)

def more_again(+page: V.Page, sess: F.Session<B.Kept>, +left: U32, +done: Bool, +batch: List<&2, D.Question>, +i: D.Instance, +a: U32, +w: U32, +hd: {done == True{} : Bool},
  h: Paged(i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w)), page, sess, done), -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))))
  -> R(Dm.Check.page(sess, left, Contract.Limits{a, w, 0, 0})):
  (serves, (full, reset)) = h
  again_page(sess, batch, i, left, a, w, serves, reset_done(done, B.Kept, sess, batch, hd, reset),
    full_nil(i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w)), page, full_done(done, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w)), page, hd, full)), R, k)

def more_next(go: Bool, +p: Nat, +is_synth: Bool, +page: V.Page, sess: F.Session<B.Kept>, +left: U32, +done: Bool, +batch: List<&2, D.Question>, +i: D.Instance, +a: U32, +w: U32,
  eg: {go == Bool.and(done, Bool.and(Bool.pick(Bool, is_synth, Bool.not(Dm.Rows.has_found(V.Page.rows(page))), Dm.Rows.has_unknown(V.Page.rows(page))), U32.is_gt(left, 0))) : Bool},
  h: Paged(i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w)), page, sess, done), -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))),
  rec: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))) -> Then(s => R(Dm.Check.more_pages(p, is_synth, s, Contract.Limits{a, w, 0, 0})), i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))))
  -> R(Dm.Check.next_page(go, Contract.Solved{page, sess, left, done}, Contract.Limits{a, w, 0, 0}, s => Dm.Check.more_pages(p, is_synth, s, Contract.Limits{a, w, 0, 0}))):
  match go:
    case False{}:
      k(page, sess, left, done, h)
    case True{}:
      +hd : {done == True{} : Bool} = bool_and_l(done, Bool.and(Bool.pick(Bool, is_synth, Bool.not(Dm.Rows.has_found(V.Page.rows(page))), Dm.Rows.has_unknown(V.Page.rows(page))), U32.is_gt(left, 0)), Equal.sym(Bool, True{}, Bool.and(done, Bool.and(Bool.pick(Bool, is_synth, Bool.not(Dm.Rows.has_found(V.Page.rows(page))), Dm.Rows.has_unknown(V.Page.rows(page))), U32.is_gt(left, 0))), eg))
      more_again(page, sess, left, done, batch, i, a, w, hd, h,
        s => R(Dm.Check.more_pages(p, is_synth, s, Contract.Limits{a, w, 0, 0})),
        rec(k))

def more_full(rem: Nat, +is_synth: Bool, +page: V.Page, sess: F.Session<B.Kept>, +left: U32, +done: Bool, +batch: List<&2, D.Question>, +i: D.Instance, +a: U32, +w: U32,
  h: Paged(i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w)), page, sess, done), -R: Pg.Solved(B.Kept) -> Type, k: Then(R, i, batch, U32.to_nat(a), Bool.not(U32.is_zero(w))))
  -> R(Dm.Check.more_pages(rem, is_synth, Contract.Solved{page, sess, left, done}, Contract.Limits{a, w, 0, 0})):
  match rem:
    case 0n:
      k(page, sess, left, done, h)
    case 1n++p:
      +rows = V.Page.rows(page)
      +need = Bool.pick(Bool, is_synth, Bool.not(Dm.Rows.has_found(rows)), Dm.Rows.has_unknown(rows))
      +go = Bool.and(done, Bool.and(need, U32.is_gt(left, 0)))
      more_next(go, p, is_synth, page, sess, left, done, batch, i, a, w, {==}, h, R, k,
        k2 => page2 => sess2 => left2 => done2 => h2 => more_full(p, is_synth, page2, sess2, left2, done2, batch, i, a, w, h2, R, k2))

# The rows of a done page are the names asked, in their order
# ----------------------------------------------------------

def hint_texts(hs: List<&2, Sl.Hint>) -> List<&2, X.Bytes>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, rest}:
      Con{Dm.Hint.format(h), hint_texts(rest)}

def of_rows(rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>) -> List<&2, Sp.Spec.Row>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{Sl.Row{_, v, _, hs}, rest}:
      Con{Sp.Spec.Row{Sd.Byte.from_u32(Dm.Verdict.char(v)), Dm.Names.head(keys), hint_texts(hs)}, of_rows(rest, Dm.Names.tail(keys))}

def len_of_rows(rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>) -> {List.length(&2, Sp.Spec.Row, of_rows(rows, keys)) == List.length(&2, Sl.Row, rows) : Nat}:
  match rows:
    case Nil{}:
      {==}
    case Con{Sl.Row{_, _, _, _}, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Sp.Spec.Row, of_rows(rest, Dm.Names.tail(keys))), List.length(&2, Sl.Row, rest), len_of_rows(rest, Dm.Names.tail(keys)))

def len_texts(hs: List<&2, Sl.Hint>) -> {List.length(&2, X.Bytes, hint_texts(hs)) == List.length(&2, Sl.Hint, hs) : Nat}:
  match hs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, X.Bytes, hint_texts(rest)), List.length(&2, Sl.Hint, rest), len_texts(rest))

def hint_bytes(hs: List<&2, Sl.Hint>, +r: X.Bytes) -> {Dm.Put.hints.go(hs, r) == Sp.Spec.texts(hint_texts(hs), r) : X.Bytes}:
  match hs:
    case Nil{}:
      {==}
    case Con{h, rest}:
      Equal.cong(X.Bytes, X.Bytes, z => Dm.Put.lp(Dm.Hint.format(h), z), Dm.Put.hints.go(rest, r), Sp.Spec.texts(hint_texts(rest), r), hint_bytes(rest, r))

def row_bytes(+v: U32, +name: X.Bytes, +n: Nat, +m: Nat, +e: {n == m : Nat}, +a: X.Bytes, +b: X.Bytes, +eab: {a == b : X.Bytes})
  -> {Dm.Put(v, Dm.Put.lp(name, Dm.Put.u32(U32.from_nat(m), a))) == Con{Sd.Byte.from_u32(v), Sp.Spec.text(name, Sp.Spec.u32(U32.from_nat(n), b))} : X.Bytes}:
  %Equal.sym(Nat, n, m, e) : {Dm.Put(v, Dm.Put.lp(name, Dm.Put.u32(U32.from_nat(m), a))) == Con{Sd.Byte.from_u32(v), Sp.Spec.text(name, Sp.Spec.u32(U32.from_nat(_), b))} : X.Bytes}
  %eab : {Dm.Put(v, Dm.Put.lp(name, Dm.Put.u32(U32.from_nat(m), a))) == Con{Sd.Byte.from_u32(v), Sp.Spec.text(name, Sp.Spec.u32(U32.from_nat(m), _))} : X.Bytes}
  {==}

def rows_bytes(rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>) -> {Dm.Put.rows.go(rows, keys, Nil{}) == Sp.Spec.rows(of_rows(rows, keys), Nil{}) : X.Bytes}:
  match rows:
    case Nil{}:
      {==}
    case Con{Sl.Row{_, v, _, +hs}, +rest}:
      +more = Dm.Put.rows.go(rest, Dm.Names.tail(keys), Nil{})
      +theirs = Sp.Spec.rows(of_rows(rest, Dm.Names.tail(keys)), Nil{})
      row_bytes(Dm.Verdict.char(v), Dm.Names.head(keys), List.length(&2, X.Bytes, hint_texts(hs)), List.length(&2, Sl.Hint, hs), len_texts(hs),
        Dm.Put.hints.go(hs, more), Sp.Spec.texts(hint_texts(hs), theirs),
        Equal.trans(X.Bytes, Dm.Put.hints.go(hs, more), Sp.Spec.texts(hint_texts(hs), more), Sp.Spec.texts(hint_texts(hs), theirs), hint_bytes(hs, more),
          Equal.cong(X.Bytes, X.Bytes, z => Sp.Spec.texts(hint_texts(hs), z), more, theirs, rows_bytes(rest, Dm.Names.tail(keys)))))

def le_succ(n: Nat) -> {Nat.is_le(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le_succ(p)

def sub_succ(n: Nat) -> {Nat.sub(1n+n, n) == 1n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub_succ(p)

# the keys of the row at the position 1n+at, when the names from at on are prev and then k and sfx
def key_next(y: V.Say, +at: Nat, +prev: X.Bytes, +k: X.Bytes, +sfx: List<&2, X.Bytes>, +all: List<&2, X.Bytes>, +more: List<&2, Sl.Row>)
  -> {Dm.Rows.names(Con{V.Say.row(y, 1n+at), more}, all, at, Con{prev, Con{k, sfx}}) == Con{k, Dm.Rows.names(more, all, 1n+at, Con{k, sfx})} : List<&2, X.Bytes>}:
  match y:
    case V.Say.found{_}:
      %Equal.sym(Bool, Nat.is_le(at, 1n+at), True{}, le_succ(at)) : {Con{Dm.Names.head(Bool.pick(List<&2, X.Bytes>, _, List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, Nat.sub(1n+at, at)), List.drop(&2, X.Bytes, all, 1n+at))), Dm.Rows.names(more, all, 1n+at, Bool.pick(List<&2, X.Bytes>, _, List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, Nat.sub(1n+at, at)), List.drop(&2, X.Bytes, all, 1n+at)))} == Con{k, Dm.Rows.names(more, all, 1n+at, Con{k, sfx})} : List<&2, X.Bytes>}
      %Equal.sym(Nat, Nat.sub(1n+at, at), 1n, sub_succ(at)) : {Con{Dm.Names.head(List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, _)), Dm.Rows.names(more, all, 1n+at, List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, _))} == Con{k, Dm.Rows.names(more, all, 1n+at, Con{k, sfx})} : List<&2, X.Bytes>}
      {==}
    case V.Say.unknown{_}:
      %Equal.sym(Bool, Nat.is_le(at, 1n+at), True{}, le_succ(at)) : {Con{Dm.Names.head(Bool.pick(List<&2, X.Bytes>, _, List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, Nat.sub(1n+at, at)), List.drop(&2, X.Bytes, all, 1n+at))), Dm.Rows.names(more, all, 1n+at, Bool.pick(List<&2, X.Bytes>, _, List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, Nat.sub(1n+at, at)), List.drop(&2, X.Bytes, all, 1n+at)))} == Con{k, Dm.Rows.names(more, all, 1n+at, Con{k, sfx})} : List<&2, X.Bytes>}
      %Equal.sym(Nat, Nat.sub(1n+at, at), 1n, sub_succ(at)) : {Con{Dm.Names.head(List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, _)), Dm.Rows.names(more, all, 1n+at, List.drop(&2, X.Bytes, Con{prev, Con{k, sfx}}, _))} == Con{k, Dm.Rows.names(more, all, 1n+at, Con{k, sfx})} : List<&2, X.Bytes>}
      {==}

def answered(+m: Nat, +ks: List<&2, X.Bytes>) -> Data:
  {D.Questions.drop(m, Dm.Check.batch(ks)) == Nil{} : List<&2, D.Question>}

def nil_only(xs: List<&2, D.Question>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{_, _}:
      Empty

def no_answer(-A: Data, -q: D.Question, -r: List<&2, D.Question>, e: {Con{q, r} == Nil{} : List<&2, D.Question>}) -> A:
  Empty.absurd(A, (%Equal.sym(List<&2, D.Question>, Con{q, r}, Nil{}, e) : nil_only(_); Unit{} : Empty))

def keys_from(sfx: List<&2, X.Bytes>, m: Nat, +c: V.Compiled, +room: Bool, +at: Nat, +prev: X.Bytes, +all: List<&2, X.Bytes>, h: answered(m, sfx))
  -> {Dm.Rows.names(V.Says.rows(V.Says.of(m, Dm.Check.batch(sfx), c, room), 1n+at), all, at, Con{prev, sfx}) == sfx : List<&2, X.Bytes>}:
  match sfx m:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{k, r} 0n:
      no_answer({Dm.Rows.names(V.Says.rows(V.Says.of(0n, Dm.Check.batch(Con{k, r}), c, room), 1n+at), all, at, Con{prev, Con{k, r}}) == Con{k, r} : List<&2, X.Bytes>}, Dm.Check.question(k), Dm.Check.batch(r), h)
    case Con{+k, +r} 1n++p:
      +y = V.Say.of(c, Dm.Check.question(k), room)
      +more = V.Says.rows(V.Says.of(p, Dm.Check.batch(r), c, room), 2n+at)
      Equal.trans(List<&2, X.Bytes>, Dm.Rows.names(Con{V.Say.row(y, 1n+at), more}, all, at, Con{prev, Con{k, r}}), Con{k, Dm.Rows.names(more, all, 1n+at, Con{k, r})}, Con{k, r},
        key_next(y, at, prev, k, r, all, more),
        Equal.cong(List<&2, X.Bytes>, List<&2, X.Bytes>, z => Con{k, z}, Dm.Rows.names(more, all, 1n+at, Con{k, r}), r, keys_from(r, p, c, room, 1n+at, k, all, h)))

def key_first(y: V.Say, +k: X.Bytes, +sfx: List<&2, X.Bytes>, +more: List<&2, Sl.Row>)
  -> {Dm.Rows.names(Con{V.Say.row(y, 0n), more}, Con{k, sfx}, 0n, Con{k, sfx}) == Con{k, Dm.Rows.names(more, Con{k, sfx}, 0n, Con{k, sfx})} : List<&2, X.Bytes>}:
  match y:
    case V.Say.found{_}:
      {==}
    case V.Say.unknown{_}:
      {==}

def keys_all(ks: List<&2, X.Bytes>, m: Nat, +c: V.Compiled, +room: Bool, h: answered(m, ks))
  -> {Dm.Rows.names(V.Says.rows(V.Says.of(m, Dm.Check.batch(ks), c, room), 0n), ks, 0n, ks) == ks : List<&2, X.Bytes>}:
  match ks m:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{k, r} 0n:
      no_answer({Dm.Rows.names(V.Says.rows(V.Says.of(0n, Dm.Check.batch(Con{k, r}), c, room), 0n), Con{k, r}, 0n, Con{k, r}) == Con{k, r} : List<&2, X.Bytes>}, Dm.Check.question(k), Dm.Check.batch(r), h)
    case Con{+k, +r} 1n++p:
      +y = V.Say.of(c, Dm.Check.question(k), room)
      +more = V.Says.rows(V.Says.of(p, Dm.Check.batch(r), c, room), 1n)
      Equal.trans(List<&2, X.Bytes>, Dm.Rows.names(Con{V.Say.row(y, 0n), more}, Con{k, r}, 0n, Con{k, r}), Con{k, Dm.Rows.names(more, Con{k, r}, 0n, Con{k, r})}, Con{k, r},
        key_first(y, k, r, more),
        Equal.cong(List<&2, X.Bytes>, List<&2, X.Bytes>, z => Con{k, z}, Dm.Rows.names(more, Con{k, r}, 0n, Con{k, r}), r, keys_from(r, p, c, room, 0n, k, Con{k, r}, h)))

def name_one(y: V.Say, +at: Nat, +k: X.Bytes, +keys: List<&2, X.Bytes>, +more: List<&2, Sl.Row>)
  -> {Sp.Spec.names(of_rows(Con{V.Say.row(y, at), more}, Con{k, keys})) == Con{k, Sp.Spec.names(of_rows(more, keys))} : List<&2, X.Bytes>}:
  match y:
    case V.Say.found{_}:
      {==}
    case V.Say.unknown{_}:
      {==}

def names_of(ks: List<&2, X.Bytes>, m: Nat, +c: V.Compiled, +room: Bool, +at: Nat, h: answered(m, ks))
  -> {Sp.Spec.names(of_rows(V.Says.rows(V.Says.of(m, Dm.Check.batch(ks), c, room), at), ks)) == ks : List<&2, X.Bytes>}:
  match ks m:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{k, r} 0n:
      no_answer({Sp.Spec.names(of_rows(V.Says.rows(V.Says.of(0n, Dm.Check.batch(Con{k, r}), c, room), at), Con{k, r})) == Con{k, r} : List<&2, X.Bytes>}, Dm.Check.question(k), Dm.Check.batch(r), h)
    case Con{+k, +r} 1n++p:
      +y = V.Say.of(c, Dm.Check.question(k), room)
      +more = V.Says.rows(V.Says.of(p, Dm.Check.batch(r), c, room), 1n+at)
      Equal.trans(List<&2, X.Bytes>, Sp.Spec.names(of_rows(Con{V.Say.row(y, at), more}, Con{k, r})), Con{k, Sp.Spec.names(of_rows(more, r))}, Con{k, r},
        name_one(y, at, k, r, more),
        Equal.cong(List<&2, X.Bytes>, List<&2, X.Bytes>, z => Con{k, z}, Sp.Spec.names(of_rows(more, r)), r, names_of(r, p, c, room, 1n+at, h)))

# A row that reads '1' is a found answer
# --------------------------------------

def AllSay(ks: List<&2, X.Bytes>, +c: V.Compiled, +room: Bool) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(k), room) == V.Say.found{told} : V.Say}>, _ => AllSay(rest, c, room)>

def not_found(e: {Sd.Byte.from_u32(63) == Sd.Byte.from_u32(49) : Word(8n)}) -> Empty:
  +h : {False{} == True{} : Bool} = Equal.cong(Word(8n), Bool, z => Sd.Name.is_eq([z], [Sd.Byte.from_u32(49)]), Sd.Byte.from_u32(63), Sd.Byte.from_u32(49), e)
  (%Equal.sym(Bool, False{}, True{}, h) : is_true(_); Unit{} : Empty)

def say_found(y: V.Say, +at: Nat, +k: X.Bytes, +keys: List<&2, X.Bytes>, +more: List<&2, Sl.Row>, h: Sp.Spec.all_found(of_rows(Con{V.Say.row(y, at), more}, Con{k, keys})))
  -> Sigma<&2, &2, Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {y == V.Say.found{told} : V.Say}>, _ => Sp.Spec.all_found(of_rows(more, keys))>:
  match y:
    case V.Say.found{+told}:
      (_, rest) = h
      Tuple{Tuple{told, {==}}, rest}
    case V.Say.unknown{hints}:
      (e, _) = h
      Empty.absurd(Sigma<&2, &2, Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.unknown{hints} == V.Say.found{told} : V.Say}>, _ => Sp.Spec.all_found(of_rows(more, keys))>, not_found(e))

def all_say_cons(+k: X.Bytes, +r: List<&2, X.Bytes>, +c: V.Compiled, +room: Bool, -A: Data,
  x: Sigma<&2, &2, Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(k), room) == V.Say.found{told} : V.Say}>, _ => A>,
  rec: A -> AllSay(r, c, room)) -> AllSay(Con{k, r}, c, room):
  (one, rest) = x
  Tuple{one, rec(rest)}

def found_all(ks: List<&2, X.Bytes>, m: Nat, +c: V.Compiled, +room: Bool, +at: Nat, h: answered(m, ks), f: Sp.Spec.all_found(of_rows(V.Says.rows(V.Says.of(m, Dm.Check.batch(ks), c, room), at), ks))) -> AllSay(ks, c, room):
  match ks m:
    case Nil{} 0n:
      Unit{}
    case Nil{} 1n+_:
      Unit{}
    case Con{k, r} 0n:
      no_answer(AllSay(Con{k, r}, c, room), Dm.Check.question(k), Dm.Check.batch(r), h)
    case Con{+k, +r} 1n++p:
      +y = V.Say.of(c, Dm.Check.question(k), room)
      +more = V.Says.rows(V.Says.of(p, Dm.Check.batch(r), c, room), 1n+at)
      all_say_cons(k, r, c, room, Sp.Spec.all_found(of_rows(more, r)), say_found(y, at, k, r, more, f), rest => found_all(r, p, c, room, 1n+at, h, rest))

# A found answer for each def of a book makes the book good
# ---------------------------------------------------------

def fill_none(ds: List<&2, Bk.Def>) -> {D.Defs.fill(ds, Nil{}, Nil{}) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, rest}:
      Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, z => Con{Bk.Def{k, T, v, o}, z}, D.Defs.fill(rest, Nil{}, Nil{}), rest, fill_none(rest))

def no_world(w: List<&2, Bk.Term>, h: {List.length(&2, Bk.Term, w) == 0n : Nat}) -> {w == Nil{} : List<&2, Bk.Term>}:
  match w:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Empty.absurd({Con{x, r} == Nil{} : List<&2, Bk.Term>}, (%Equal.sym(Nat, 1n+List.length(&2, Bk.Term, r), 0n, h) : is_zero_nat(_); Unit{} : Empty))

def refl_body(o: Bool, +v: Bk.Term) -> CL.Body.Kept(o, v, v):
  match o:
    case True{}:
      Unit{}
    case False{}:
      {==}

def resealed_refl(ds: List<&2, Bk.Def>) -> CL.Defs.Resealed(ds, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{k, T, +v, +o}, rest}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{refl_body(o, v), resealed_refl(rest)}}}}

def seal_refl(o: Bool, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>) -> W.Seal.Stays(o, ds, ds, k):
  match o:
    case True{}:
      p => p
    case False{}:
      Unit{}

def stay_refl(fs: List<&2, Bk.Def>, -ds: List<&2, Bk.Def>) -> W.Seals.Stay(fs, ds, ds):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{k, _, _, o}, rest}:
      Tuple{seal_refl(o, ds, k), stay_refl(rest, ds)}

# what one found answer gives of the def that it asks for
def one_w(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +w: List<&2, Bk.Term>, +e: {w == Nil{} : List<&2, Bk.Term>}, x: On.One<D.Instance.fill(D.Instance{ds, Nil{}}, w), k>) -> On.One<ds, k>:
  %fill_none(ds) : On.One<_, k>
  %e : On.One<D.Defs.fill(ds, Nil{}, _), k>
  x

def wants(+k: X.Bytes) -> On.Wants(Dm.Check.question(k), k):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {D.Asked.tag.if(Bool.and(_, True{}), Contract.Obey{}, Contract.Ignore{}) == Contract.Obey{} : Contract.Tag}
  {==}

def one_said(+ds: List<&2, Bk.Def>, +k: X.Bytes, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, f: Sfd.Found<D.Instance{ds, Nil{}}, Dm.Check.question(k), room, told>) -> On.One<ds, k>:
  match f:
    case Sfd.Found{+w, v, len, _}:
      +e = no_world(w, len)
      one_w(ds, k, w, e, On.valid_one(D.Instance{ds, Nil{}}, Dm.Check.question(k), w, v, k, wants(k)))

def def_of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, x: On.One<ds, k>) -> W.Found.Def(ds, k):
  match x:
    case On.One{c, st, _}:
      st(ds, resealed_refl(ds), stay_refl(ds, ds))

def part_def(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +cs: List<&2, List<&2, Word(8n)>>, +hk: {Th.Names.has(cs, k) == True{} : Bool},
  +cl: {Sl.Defs.within(D.Defs.keep(ds, cs), cs) == True{} : Bool}, x: On.One<ds, k>) -> W.Found.Def(D.Defs.keep(ds, cs), k):
  match x:
    case On.One{_, _, pt}:
      pt(cs, hk, cl)

def one_from(+ds: List<&2, Bk.Def>, +k: X.Bytes, +c: V.Compiled, +room: Bool, +r: Ssp.Represents(c, D.Instance{ds, Nil{}}),
  x: Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(k), room) == V.Say.found{told} : V.Say}>) -> On.One<ds, k>:
  (told, e) = x
  one_said(ds, k, room, told, Sfd.found(c, D.Instance{ds, Nil{}}, Dm.Check.question(k), room, told, e, r))

def founds_cons(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, f: W.Found.Def(ds, k), more: W.Defs.Found(ds, rest)) -> W.Defs.Found(ds, Con{k, rest}):
  Tuple{f, more}

def say_head(+k: X.Bytes, +r: List<&2, X.Bytes>, +c: V.Compiled, +room: Bool, x: AllSay(Con{k, r}, c, room)) -> Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(k), room) == V.Say.found{told} : V.Say}>:
  (one, _) = x
  one

def say_tail(+k: X.Bytes, +r: List<&2, X.Bytes>, +c: V.Compiled, +room: Bool, x: AllSay(Con{k, r}, c, room)) -> AllSay(r, c, room):
  (_, rest) = x
  rest

def founds_all(ks: List<&2, X.Bytes>, +ds: List<&2, Bk.Def>, +c: V.Compiled, +room: Bool, +r: Ssp.Represents(c, D.Instance{ds, Nil{}}), +h: AllSay(ks, c, room)) -> W.Defs.Found(ds, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      founds_cons(ds, k, rest, def_of(ds, k, one_from(ds, k, c, room, r, say_head(k, rest, c, room, h))), founds_all(rest, ds, c, room, r, say_tail(k, rest, c, room, h)))

def good_all(+ds: List<&2, Bk.Def>, +c: V.Compiled, +room: Bool, +r: Ssp.Represents(c, D.Instance{ds, Nil{}}), h: AllSay(Sl.Defs.names(ds), c, room)) -> Sp.Spec.Good(ds):
  Wh.whole()(ds, founds_all(Sl.Defs.names(ds), ds, c, room, r, h))

# The roots of check all are each source declaration
# --------------------------------------------------

def trie_of(seen: List<&2, X.Bytes>) -> Nm.Trie<Unit>:
  match seen:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{k, rest}:
      Nm.Trie.set(Unit, k, Some{Unit{}}, trie_of(rest))

def has_trie_at(e: Bool, +k: X.Bytes, +rest: List<&2, X.Bytes>, +j: X.Bytes, +ee: {Sd.Name.is_eq(j, k) == e : Bool},
  ih: {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, trie_of(rest))) == Th.Names.has(rest, j) : Bool})
  -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, k, Some{Unit{}}, trie_of(rest)))) == Bool.or(Sd.Name.is_eq(k, j), Th.Names.has(rest, j)) : Bool}:
  match e:
    case True{}:
      +ejk : {j == k : X.Bytes} = Np.name.eq(j, k, ee)
      %Equal.sym(X.Bytes, j, k, ejk) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, k, Some{Unit{}}, trie_of(rest)))) == Bool.or(Sd.Name.is_eq(k, _), Th.Names.has(rest, _)) : Bool}
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, k, Some{Unit{}}, trie_of(rest))), Some{Unit{}}, Np.get.same(Unit, k, Some{Unit{}}, trie_of(rest))) : {Maybe.is_some(&2, Unit, _) == Bool.or(Sd.Name.is_eq(k, k), Th.Names.has(rest, k)) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {True{} == Bool.or(_, Th.Names.has(rest, k)) : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, k, Some{Unit{}}, trie_of(rest))), Nm.Trie.get(Unit, j, trie_of(rest)), Np.get.other(Unit, j, k, Some{Unit{}}, trie_of(rest), ee)) : {Maybe.is_some(&2, Unit, _) == Bool.or(Sd.Name.is_eq(k, j), Th.Names.has(rest, j)) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, Np.name.sym(j, k, ee)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, trie_of(rest))) == Bool.or(_, Th.Names.has(rest, j)) : Bool}
      ih

def has_trie(seen: List<&2, X.Bytes>, +j: X.Bytes) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, j, trie_of(seen))) == Th.Names.has(seen, j) : Bool}:
  match seen:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      has_trie_at(Sd.Name.is_eq(j, k), k, rest, j, {==}, has_trie(rest, j))

def dedup_next(b: Bool, +k: X.Bytes, +rest: List<&2, X.Bytes>, +seen: List<&2, X.Bytes>,
  same: {Dm.Names.dedup_go(rest, trie_of(seen)) == Sp.Spec.once(rest, seen) : List<&2, X.Bytes>},
  more: {Dm.Names.dedup_go(rest, trie_of(Con{k, seen})) == Sp.Spec.once(rest, Con{k, seen}) : List<&2, X.Bytes>})
  -> {Dm.Names.dedup_step(b, k, s => Dm.Names.dedup_go(rest, s), trie_of(seen)) == Bool.pick(List<&2, X.Bytes> -> List<&2, X.Bytes>, b, s => Sp.Spec.once(rest, s), s => Con{k, Sp.Spec.once(rest, Con{k, s})})(seen) : List<&2, X.Bytes>}:
  match b:
    case True{}:
      same
    case False{}:
      Equal.cong(List<&2, X.Bytes>, List<&2, X.Bytes>, z => Con{k, z}, Dm.Names.dedup_go(rest, trie_of(Con{k, seen})), Sp.Spec.once(rest, Con{k, seen}), more)

def dedup_once(ks: List<&2, X.Bytes>, +seen: List<&2, X.Bytes>) -> {Dm.Names.dedup_go(ks, trie_of(seen)) == Sp.Spec.once(ks, seen) : List<&2, X.Bytes>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      %Equal.sym(Bool, Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, trie_of(seen))), Th.Names.has(seen, k), has_trie(seen, k)) : {Dm.Names.dedup_step(_, k, s => Dm.Names.dedup_go(rest, s), trie_of(seen)) == Sp.Spec.once(Con{k, rest}, seen) : List<&2, X.Bytes>}
      dedup_next(Th.Names.has(seen, k), k, rest, seen, dedup_once(rest, seen), dedup_once(rest, Con{k, seen}))

def decl_items(xs: List<&2, I.Item>, +al: List<&2, Ps.Alias>, +ns: X.Bytes) -> {Dm.Scan.decl_names(xs, al, ns) == Sp.Spec.items(xs, al, ns) : List<&2, X.Bytes>}:
  match xs:
    case Nil{}:
      {==}
    case Con{I.Item{_, Nil{}}, rest}:
      decl_items(rest, al, ns)
    case Con{I.Item{_, Con{I.Decl{+k, _}, _}}, rest}:
      Equal.cong(List<&2, X.Bytes>, List<&2, X.Bytes>, z => Con{Sp.Spec.name(al, ns, k), z}, Dm.Scan.decl_names(rest, al, ns), Sp.Spec.items(rest, al, ns), decl_items(rest, al, ns))

def decl_file(b: Bool, +xs: List<&2, I.Item>, +al: List<&2, Ps.Alias>, +ns: X.Bytes, +mine: List<&2, X.Bytes>, +theirs: List<&2, X.Bytes>, +e: {mine == theirs : List<&2, X.Bytes>})
  -> {Dm.Scans.all_decls.if(b, xs, al, ns, mine) == Sp.Spec.scans.add(b, Sp.Spec.items(xs, al, ns), theirs) : List<&2, X.Bytes>}:
  match b:
    case True{}:
      e
    case False{}:
      %e : {List.append(&2, X.Bytes, Dm.Scan.decl_names(xs, al, ns), mine) == List.append(&2, X.Bytes, Sp.Spec.items(xs, al, ns), _) : List<&2, X.Bytes>}
      Equal.cong(List<&2, X.Bytes>, List<&2, X.Bytes>, z => List.append(&2, X.Bytes, z, mine), Dm.Scan.decl_names(xs, al, ns), Sp.Spec.items(xs, al, ns), decl_items(xs, al, ns))

def decl_scans(fs: List<&2, R.Scan>) -> {Dm.Scans.all_decls(fs) == Sp.Spec.scans(fs) : List<&2, X.Bytes>}:
  match fs:
    case Nil{}:
      {==}
    case Con{R.Scan{+p, +ns, +al, +xs, _}, +rest}:
      decl_file(L.Path.is_base(p), xs, al, ns, Dm.Scans.all_decls(rest), Sp.Spec.scans(rest), decl_scans(rest))

# the server's roots of check all, from the memo of the files, are the ones that the spec says
def roots_info(+f: L.Files, +m: R.Memo, +target: X.Bytes, i: Info(f, m)) -> {Dm.Scope.resolve_memo(Some{m}, Dm.Scope.all{}, target) == Sp.Spec.roots(f) : List<&2, X.Bytes>}:
  match m:
    case R.Memo{+b, +files, +fs, edges}:
      (+ss, (+es, (+e, _))) = i
      +efs : {fs == L.Steps.scans(ss) : List<&2, R.Scan>} = Equal.cong(R.Memo, List<&2, R.Scan>, z => Mw.Memo.fs(z), R.Memo{b, files, fs, T.Tip{}}, R.Memo.of(L.Steps.scans(ss)), e)
      %Equal.sym(Maybe<&2, List<&2, L.Step>>, L.Files.scans(f), Some{ss}, es) : {Dm.Names.dedup(Dm.Scans.all_decls(fs)) == Sp.Spec.roots.of(_) : List<&2, X.Bytes>}
      %efs : {Dm.Names.dedup(Dm.Scans.all_decls(fs)) == Sp.Spec.once(Sp.Spec.scans(_), Nil{}) : List<&2, X.Bytes>}
      %decl_scans(fs) : {Dm.Names.dedup(Dm.Scans.all_decls(fs)) == Sp.Spec.once(_, Nil{}) : List<&2, X.Bytes>}
      dedup_once(Dm.Scans.all_decls(fs), Nil{})

def Roots(roots: List<&2, X.Bytes>, +f: L.Files) -> Data:
  match roots:
    case Nil{}:
      Unit
    case Con{k, rest}:
      {Con{k, rest} == Sp.Spec.roots(f) : List<&2, X.Bytes>}

def roots_of(+roots: List<&2, X.Bytes>, +f: L.Files, e: {roots == Sp.Spec.roots(f) : List<&2, X.Bytes>}) -> Roots(roots, f):
  match roots:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      e

def roots_ensured(mm: Maybe<&2, R.Memo>, +f: L.Files, +target: X.Bytes, i: Ensured(mm, f)) -> Roots(Dm.Scope.resolve_memo(mm, Dm.Scope.all{}, target), f):
  match mm:
    case None{}:
      Unit{}
    case Some{+m}:
      roots_of(Dm.Scope.resolve_memo(Some{m}, Dm.Scope.all{}, target), f, roots_info(f, m, target, i))

def resolve_all(+k: L.Kept, +target: X.Bytes, h: KG(k)) -> Roots(Dm.Scope.resolve(Dm.Scope.all{}, target, k), L.Kept.f(k)):
  roots_ensured(G.Memo.ensure(k), L.Kept.f(k), target, ensured(k, h))

# Each graph command gives a memo of the files
# --------------------------------------------

def Info.hole(+f: L.Files, a: G.HolesAcc) -> Data:
  match a:
    case G.HolesAcc{m, _, _}:
      Info(f, m)

def info_cone(x: G.Filled, +f: L.Files, +kind: G.HoleKind, +i: U32, +name: X.Bytes, +path: X.Bytes, +at: U32, +c1: T.Tab<X.Bytes>, +holes: List<&2, G.Hole>, +preds: G.Adj(), +has_preds: Bool, h: Info(f, filled_m(x)))
  -> Info.hole(f, G.Holes.record.cone(x, kind, i, name, path, at, c1, holes, preds, has_preds)):
  match x:
    case G.Filled{_, _, _}:
      h

def info_record(hk: Maybe<&2, G.HoleKind>, +f: L.Files, +m: R.Memo, +i: U32, +name: X.Bytes, +path: X.Bytes, +at: U32, +c1: T.Tab<X.Bytes>, +holes: List<&2, G.Hole>, +preds: G.Adj(), +has_preds: Bool, h: Info(f, m))
  -> Info.hole(f, G.Holes.record(hk, m, L.Files.all(f), i, name, path, at, c1, holes, preds, has_preds)):
  match hk:
    case None{}:
      h
    case Some{+kind}:
      info_cone(G.Memo.fill_ids(m, L.Files.all(f), [i]), f, kind, i, name, path, at, c1, holes, preds, has_preds, info_fill(f, m, [i], h))

def info_bytes(ib: G.ItemBytes, +f: L.Files, +i: U32, +path: X.Bytes, +at: U32, +preds: G.Adj(), +has_preds: Bool, +m: R.Memo, +holes: List<&2, G.Hole>, h: Info(f, m))
  -> Info.hole(f, G.Holes.one.bytes(ib, i, path, at, L.Files.all(f), preds, has_preds, m, holes)):
  match ib:
    case G.ItemBytes{+c1, +bs}:
      +name = G.Item.name(m, i)
      info_record(G.Hole.classify(m, name, bs), f, m, i, name, path, at, c1, holes, preds, has_preds, h)

def info_one(b: Bool, +f: L.Files, +i: U32, +path: X.Bytes, +at: U32, +preds: G.Adj(), +has_preds: Bool, +m: R.Memo, +cache: T.Tab<X.Bytes>, +holes: List<&2, G.Hole>, h: Info(f, m))
  -> Info.hole(f, G.Holes.one(b, i, path, at, L.Files.all(f), preds, has_preds, m, cache, holes)):
  match b:
    case True{}:
      h
    case False{}:
      info_bytes(G.Item.bytes(m, L.Files.all(f), i, cache), f, i, path, at, preds, has_preds, m, holes, h)

def info_loc(l: G.Loc, +f: L.Files, +i: U32, +preds: G.Adj(), +has_preds: Bool, +m: R.Memo, +cache: T.Tab<X.Bytes>, +holes: List<&2, G.Hole>, h: Info(f, m))
  -> Info.hole(f, G.Holes.scan.loc(l, i, L.Files.all(f), preds, has_preds, m, cache, holes)):
  match l:
    case G.Loc{+path, +at, _}:
      info_one(L.Path.is_base(path), f, i, path, at, preds, has_preds, m, cache, holes, h)

def info_scan(ids: List<&2, U32>, +f: L.Files, +preds: G.Adj(), +has_preds: Bool, a: G.HolesAcc, h: Info.hole(f, a)) -> Info.hole(f, G.Holes.scan(ids, L.Files.all(f), preds, has_preds, a)):
  match ids a:
    case Nil{} G.HolesAcc{_, _, _}:
      h
    case Con{+i, rest} G.HolesAcc{+m, +cache, +holes}:
      info_scan(rest, f, preds, has_preds, G.Holes.scan.loc(G.Item.loc(m, L.Files.all(f), i), i, L.Files.all(f), preds, has_preds, m, cache, holes),
        info_loc(G.Item.loc(m, L.Files.all(f), i), f, i, preds, has_preds, m, cache, holes, h))

def holes_m(r: G.HolesRes) -> R.Memo:
  match r:
    case G.HolesRes{m, _}:
      m

def info_done(a: G.HolesAcc, +f: L.Files, h: Info.hole(f, a)) -> Info(f, holes_m(G.Holes.done(a))):
  match a:
    case G.HolesAcc{_, _, _}:
      h

def info_dfs(d: G.Dfs, +f: L.Files, +m1: R.Memo, +items: List<&2, U32>, h: Info(f, m1)) -> Info(f, holes_m(G.Reach.holes.dfs(d, m1, items, L.Files.all(f)))):
  match d:
    case G.Dfs{_, _, +preds, _}:
      info_done(G.Holes.scan(items, L.Files.all(f), preds, True{}, G.HolesAcc{m1, T.Tip{}, Nil{}}), f,
        info_scan(items, f, preds, True{}, G.HolesAcc{m1, T.Tip{}, Nil{}}, h))

def info_filled(x: G.Filled, +f: L.Files, +s: U32, h: Info(f, filled_m(x))) -> Info(f, holes_m(G.Reach.holes.filled(x, s, L.Files.all(f)))):
  match x:
    case G.Filled{+m1, +items, _}:
      info_dfs(G.Dfs.go(G.Graph.fuel(), G.Memo.edges(m1), [G.DfsFrame.enter{s}], G.Dfs{T.Tip{}, Nil{}, T.Tip{}, T.Tip{}}), f, m1, items, h)

def info_starts(starts: List<&2, U32>, +f: L.Files, +m: R.Memo, h: Info(f, m)) -> Info(f, holes_m(G.Reach.holes.starts(starts, m, L.Files.all(f)))):
  match starts:
    case Nil{}:
      h
    case Con{+s, +rest}:
      info_filled(G.Memo.fill_ids(m, L.Files.all(f), Con{s, rest}), f, s, info_fill(f, m, Con{s, rest}, h))

def info_holes(root: Maybe<&2, X.Bytes>, +f: L.Files, +m: R.Memo, h: Info(f, m)) -> Info(f, holes_m(G.Reach.holes(m, L.Files.all(f), root))):
  match root:
    case Some{+r}:
      info_starts(G.Memo.ids(m, r), f, m, h)
    case None{}:
      +ids = G.Scans.non_base_ids(G.Memo.scans(m), 0)
      info_done(G.Holes.scan(ids, L.Files.all(f), T.Tip{}, False{}, G.HolesAcc{m, T.Tip{}, Nil{}}), f,
        info_scan(ids, f, T.Tip{}, False{}, G.HolesAcc{m, T.Tip{}, Nil{}}, h))

def path_m(r: G.PathRes) -> R.Memo:
  match r:
    case G.PathRes{m, _}:
      m

def info_path_of(x: G.Filled, +f: L.Files, +starts: List<&2, U32>, +goals: List<&2, U32>, h: Info(f, filled_m(x))) -> Info(f, path_m(G.Reach.path.of(x, starts, goals))):
  match x:
    case G.Filled{_, _, _}:
      h

def info_path(+f: L.Files, +m: R.Memo, +entry: X.Bytes, +target: X.Bytes, h: Info(f, m)) -> Info(f, path_m(G.Reach.path(m, L.Files.all(f), entry, target))):
  +starts = G.Memo.ids(m, entry)
  info_path_of(G.Memo.fill_ids(m, L.Files.all(f), starts), f, starts, G.Memo.ids(m, target), info_fill(f, m, starts, h))

def cone_m(r: G.ConeRes) -> R.Memo:
  match r:
    case G.ConeRes{m, _}:
      m

def info_cone_of(x: G.Filled, +f: L.Files, h: Info(f, filled_m(x))) -> Info(f, cone_m(G.Reach.cone.of(x, L.Files.all(f)))):
  match x:
    case G.Filled{_, _, _}:
      h

def info_reach_cone(+f: L.Files, +m: R.Memo, +target: X.Bytes, h: Info(f, m)) -> Info(f, cone_m(G.Reach.cone(m, L.Files.all(f), target))):
  +ids = R.Ids.of([target], R.Known.decls(G.Memo.known(m)), Nil{})
  info_cone_of(G.Memo.fill_ids(m, L.Files.all(f), ids), f, info_fill(f, m, ids, h))

def hubs_m(r: G.HubsRes) -> R.Memo:
  match r:
    case G.HubsRes{m, _}:
      m

def info_hubs_of(x: G.Filled, +f: L.Files, +root: U32, +top_k: U32, h: Info(f, filled_m(x))) -> Info(f, hubs_m(G.Reach.hubs.of(x, root, top_k))):
  match x:
    case G.Filled{_, _, _}:
      h

def info_hubs(starts: List<&2, U32>, +f: L.Files, +m: R.Memo, +top_k: U32, h: Info(f, m)) -> Info(f, hubs_m(G.Reach.hubs.starts(starts, m, L.Files.all(f), top_k))):
  match starts:
    case Nil{}:
      h
    case Con{+s, +rest}:
      info_hubs_of(G.Memo.fill_ids(m, L.Files.all(f), Con{s, rest}), f, s, top_k, info_fill(f, m, Con{s, rest}, h))

# What holds of each state that the server reaches
# -----------------------------------------------

# The spec's book and names against the server's
# ----------------------------------------------

# the book that the server emits for check all and for check cone
def Emit.book(+files: L.Files, +roots: List<&2, X.Bytes>) -> Dm.Emitted:
  Dm.Load.emit(L.Fresh(files, roots), False{}, True{}, None{})

def Emitted.book(em: Dm.Emitted) -> Maybe<&2, List<&2, Bk.Def>>:
  match em:
    case Dm.Emitted.ok{ds}:
      Some{ds}
    case Dm.Emitted.err{_}:
      None{}

# after emit, the server's steps for a module do nothing
def book_emit(o: Es.Out<List<&2, Kr.Def>>)
  -> {Emitted.book(Dm.Emitted.of(Es.C.bind.go(List<&2, Kr.Def>, List<&2, Kr.Def>, o, ds =>
       Es.C.bind(Unit, List<&2, Kr.Def>, Es.C.if(Unit, False{}, u => Es.C.bind(Unit, Unit, La.Book.no_bare(ds), v => La.Book.runs()), u => Es.C.pure(Unit, Unit{})), u => Es.C.pure(List<&2, Kr.Def>, ds)))))
      == Sp.Spec.book.out(o) : Maybe<&2, List<&2, Bk.Def>>}:
  match o:
    case Es.Got{Es.Run{_, _}, _}:
      {==}
    case Es.Exc{Es.Run{_, _}, x}:
      match x:
        case Es.Exn.bad{_, _}:
          {==}
        case Es.Exn.out{_, _}:
          {==}
        case Es.Exn.model{_}:
          {==}
        case Es.Exn.group{_}:
          {==}
        case Es.Exn.again{}:
          {==}

def book_laws(q: Es.Out<Unit>)
  -> {Emitted.book(Dm.Emitted.of(Es.C.bind.go(Unit, List<&2, Kr.Def>, q, u => Es.C.bind(List<&2, Kr.Def>, List<&2, Kr.Def>, E.Book.emit(), ds =>
       Es.C.bind(Unit, List<&2, Kr.Def>, Es.C.if(Unit, False{}, v => Es.C.bind(Unit, Unit, La.Book.no_bare(ds), w => La.Book.runs()), v => Es.C.pure(Unit, Unit{})), v => Es.C.pure(List<&2, Kr.Def>, ds))))))
      == Sp.Spec.book.out(Es.C.bind.go(Unit, List<&2, Kr.Def>, q, u => E.Book.emit())) : Maybe<&2, List<&2, Bk.Def>>}:
  match q:
    case Es.Got{w, _}:
      book_emit(E.Book.emit()(w))
    case Es.Exc{Es.Run{_, _}, x}:
      match x:
        case Es.Exn.bad{_, _}:
          {==}
        case Es.Exn.out{_, _}:
          {==}
        case Es.Exn.model{_}:
          {==}
        case Es.Exn.group{_}:
          {==}
        case Es.Exn.again{}:
          {==}

def book_same(r: L.Res) -> {Emitted.book(Dm.Load.emit(r, False{}, True{}, None{})) == Sp.Spec.book.res(r) : Maybe<&2, List<&2, Bk.Def>>}:
  match r:
    case L.Res.bad{_, _, _}:
      {==}
    case L.Res.ok{l}:
      +w = L.Load.program(l)
      book_laws(La.Book.laws()(Es.Run{Es.St.first(Ps.World.book(w), Ps.World.names(w), True{}), Q.Ses.first}))

def book_of(+files: L.Files, +roots: List<&2, X.Bytes>, +ds: List<&2, Bk.Def>, e: {Emit.book(files, roots) == Dm.Emitted.ok{ds} : Dm.Emitted})
  -> {Sp.Spec.book(files, roots) == Some{ds} : Maybe<&2, List<&2, Bk.Def>>}:
  Equal.trans(Maybe<&2, List<&2, Bk.Def>>, Sp.Spec.book(files, roots), Emitted.book(Emit.book(files, roots)), Some{ds},
    Equal.sym(Maybe<&2, List<&2, Bk.Def>>, Emitted.book(Emit.book(files, roots)), Sp.Spec.book(files, roots), book_same(L.Fresh(files, roots))),
    Equal.cong(Dm.Emitted, Maybe<&2, List<&2, Bk.Def>>, z => Emitted.book(z), Emit.book(files, roots), Dm.Emitted.ok{ds}, e))

# when check all finds no foreign def, the front parsed none
def some_none(-A: Data, -P: Type, -x: A, h: {Some{x} == None{} : Maybe<&2, A>}) -> P:
  false_eq_true(P, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), Some{x}, None{}, h)))

def decl_native(t: Maybe<&2, T.Tld>, e: {Dm.Foreign.is(t) == False{} : Bool}) -> {Sp.Spec.native.decl(t) == True{} : Bool}:
  match t:
    case None{}:
      {==}
    case Some{T.Dat{_, _, _, _, _, _}}:
      {==}
    case Some{T.Def{_, _, _, _, _, _, True{}, False{}, _, _}}:
      false_eq_true({Sp.Spec.native.decl(t) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, e))
    case Some{T.Def{_, _, _, _, _, _, True{}, True{}, _, _}}:
      {==}
    case Some{T.Def{_, _, _, _, _, _, False{}, _, _, _}}:
      {==}

def next_none(hit: Bool, +k: U32, more: Unit -> Maybe<&2, U32>, e: {Dm.Foreign.next(hit, k, more) == None{} : Maybe<&2, U32>})
  -> Sigma<&2, &2, {hit == False{} : Bool}, _ => {more(Unit{}) == None{} : Maybe<&2, U32>}>:
  match hit:
    case True{}:
      some_none(U32, Sigma<&2, &2, {True{} == False{} : Bool}, _ => {more(Unit{}) == None{} : Maybe<&2, U32>}>, k, e)
    case False{}:
      Tuple{{==}, e}

def native_both(+t: Maybe<&2, T.Tld>, +rest: List<&2, U32>, +bk: T.Book, x: Sigma<&2, &2, {Dm.Foreign.is(t) == False{} : Bool}, _ => {Dm.Foreign.find(rest, bk) == None{} : Maybe<&2, U32>}>,
  more: @p: {Dm.Foreign.find(rest, bk) == None{} : Maybe<&2, U32>} -> {Sp.Spec.native.all(rest, bk) == True{} : Bool}) -> {Bool.and(Sp.Spec.native.decl(t), Sp.Spec.native.all(rest, bk)) == True{} : Bool}:
  (here, there) = x
  bool_and_mk(Sp.Spec.native.decl(t), Sp.Spec.native.all(rest, bk), decl_native(t, here), more(there))

def find_native(ks: List<&2, U32>, +bk: T.Book, e: {Dm.Foreign.find(ks, bk) == None{} : Maybe<&2, U32>}) -> {Sp.Spec.native.all(ks, bk) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      native_both(T.Book.tld(bk, k), rest, bk, next_none(Dm.Foreign.is(T.Book.tld(bk, k)), k, u => Dm.Foreign.find(rest, bk), e), p => find_native(rest, bk, p))

def said_none(m: Maybe<&2, U32>, +w: Ps.World, +files: L.Files, e: {Dm.Foreign.said(m, w, files) == None{} : Maybe<&2, X.Bytes>}) -> {m == None{} : Maybe<&2, U32>}:
  match m:
    case Some{+k}:
      some_none(X.Bytes, {Some{k} == None{} : Maybe<&2, U32>}, Dm.Foreign.why(k, w, files), e)
    case None{}:
      {==}

def native_of(r: L.Res, +files: L.Files, e: {Dm.Foreign.of(r, Dm.Scope.all{}, files) == None{} : Maybe<&2, X.Bytes>}) -> {Sp.Spec.native(r) == True{} : Bool}:
  match r:
    case L.Res.bad{_, _, _}:
      {==}
    case L.Res.ok{l}:
      +w = L.Load.program(l)
      find_native(T.Book.names(Ps.World.book(w)), Ps.World.book(w), said_none(Dm.Foreign.find(T.Book.names(Ps.World.book(w)), Ps.World.book(w)), w, files, e))

# what a check all knows of the source
def Native(sc: Dm.Scope, is_synth: Bool, +files: L.Files, +roots: List<&2, X.Bytes>) -> Data:
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      {Sp.Spec.native(L.Fresh(files, roots)) == True{} : Bool}
    case _ _:
      Unit

# the server finds a def by its name exactly when the book has one of that name
def or_true(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or_false(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def known_step(b: Bool, +j: List<&2, Word(8n)>, +d: Bk.Def, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +more: Bool, +e: {Sd.Name.is_eq(j, k) == b : Bool})
  -> {Bool.or(more, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{d}, t)))) == Bool.or(Bool.or(b, more), Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t))) : Bool}:
  match b:
    case True{}:
      +ejk : {j == k : List<&2, Word(8n)>} = Np.name.eq(j, k, e)
      %ejk : {Bool.or(more, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, j, Some{d}, t)))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Nm.Trie.set(Bk.Def, j, Some{d}, t)), Some{d}, Np.get.same(Bk.Def, j, Some{d}, t)) : {Bool.or(more, Maybe.is_some(&2, Bk.Def, _)) == True{} : Bool}
      or_true(more)
    case False{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, j, Some{d}, t)), Nm.Trie.get(Bk.Def, k, t), Np.get.other(Bk.Def, k, j, Some{d}, t, Np.name.sym(j, k, e)))
        : {Bool.or(more, Maybe.is_some(&2, Bk.Def, _)) == Bool.or(more, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t))) : Bool}
      {==}

def known(ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>)
  -> {Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Dm.Defs.trie(ds, t))) == Bool.or(Th.Names.has(Sl.Defs.names(ds), k), Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t))) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+j, +T, +v, +o}, +rest}:
      +d : Bk.Def = Bk.Def{j, T, v, o}
      +t1 = Nm.Trie.set(Bk.Def, j, Some{d}, t)
      Equal.trans(Bool, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Dm.Defs.trie(rest, t1))), Bool.or(Th.Names.has(Sl.Defs.names(rest), k), Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t1))),
        Bool.or(Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(Sl.Defs.names(rest), k)), Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t))),
        known(rest, t1, k), known_step(Sd.Name.is_eq(j, k), j, d, t, k, Th.Names.has(Sl.Defs.names(rest), k), {==}))

def kernel_pick(a: Bool, +b: Bool, +x: X.Bytes, +y: X.Bytes, +e: {a == b : Bool}) -> {Bool.pick(X.Bytes, a, x, y) == Bool.pick(X.Bytes, b, x, y) : X.Bytes}:
  Equal.cong(Bool, X.Bytes, z => Bool.pick(X.Bytes, z, x, y), a, b, e)

def kernel_is(+ds: List<&2, Bk.Def>, +k: X.Bytes) -> {Dm.Kernel.name(k, Dm.Defs.trie(ds, Nm.Trie.empty{})) == Sp.Spec.kernel(ds, k) : X.Bytes}:
  kernel_pick(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Dm.Defs.trie(ds, Nm.Trie.empty{}))), Th.Names.has(Sl.Defs.names(ds), k), k, Ei.Bytes.tt(k, True{}),
    Equal.trans(Bool, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Dm.Defs.trie(ds, Nm.Trie.empty{}))), Bool.or(Th.Names.has(Sl.Defs.names(ds), k), False{}), Th.Names.has(Sl.Defs.names(ds), k),
      known(ds, Nm.Trie.empty{}, k), or_false(Th.Names.has(Sl.Defs.names(ds), k))))

def From.Of(+files: L.Files, +roots: List<&2, X.Bytes>, +sd: List<&2, Bk.Def>, +st: Nm.Trie<Bk.Def>, +so: List<&2, X.Bytes>) -> Data:
  Sigma<&2, &2, {Emit.book(files, roots) == Dm.Emitted.ok{sd} : Dm.Emitted}, _ =>
    Sigma<&2, &2, {st == Dm.Defs.trie(sd, Nm.Trie.empty{}) : Nm.Trie<Bk.Def>}, _ => {so == Nil{} : List<&2, X.Bytes>}>>

def From.Good(sr: Dm.From, +files: L.Files, +sd: List<&2, Bk.Def>, +st: Nm.Trie<Bk.Def>, +so: List<&2, X.Bytes>) -> Data:
  match sr:
    case Dm.From.stale{}:
      Unit
    case Dm.From.roots{}:
      Sigma<&2, &2, List<&2, X.Bytes>, roots => From.Of(files, roots, sd, st, so)>
    case Dm.From.all{}:
      Sigma<&2, &2, {Sp.Spec.native(L.Fresh(files, Sp.Spec.roots(files))) == True{} : Bool}, _ => From.Of(files, Sp.Spec.roots(files), sd, st, so)>

def Core.of(+files: L.Files, +kp: L.Kept, +sd: List<&2, Bk.Def>, +st: Nm.Trie<Bk.Def>, +so: List<&2, X.Bytes>, sr: Dm.From) -> Data:
  Sigma<&2, &2, KG(kp), _ => Sigma<&2, &2, {L.Kept.f(kp) == files : L.Files}, _ => From.Good(sr, files, sd, st, so)>>

def Core(+files: L.Files, meta: Dm.Meta) -> Data:
  match meta:
    case Dm.Meta{_, kp, +sd, +st, +so, sr, _, _, _, _, _, _, _, _}:
      Core.of(files, kp, sd, st, so, sr)

def Sk.of(cur: Dm.Cursor, sk: Maybe<&1, F.Kept<B.Kept>>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>) -> Type:
  match cur:
    case Dm.Cursor.check{sess, _, _, _, _}:
      Sigma<List<&2, D.Question>, batch => Serves(sess, D.Instance{sd, so}, batch)>
    case _:
      SkOpt.Ok(sk, sd, so)

def Sk(cur: Dm.Cursor, sk: Maybe<&1, F.Kept<B.Kept>>, meta: Dm.Meta) -> Type:
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Sk.of(cur, sk, sd, so)

def Inv(+files: L.Files, d: Dm.Demand) -> Type:
  match d:
    case Dm.Demand{+meta, sk, cur}:
      Sigma<Core(files, meta), _ => Sk(cur, sk, meta)>

# the claim of a check reply
def Claim(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, +said: X.Bytes) -> Type:
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      Sp.Spec.Answers.all(said, files)
    case Dm.Scope.cone{} False{}:
      Sp.Spec.Answers.cone(said, files, target)
    case _ _:
      Unit

def Post(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, -t: Dm.Turn) -> Type:
  Sigma<Inv(files, Sp.Spec.next(t)), _ => Claim(sc, is_synth, target, files, Sp.Spec.said(t))>

def first_is_rows(xs: X.Bytes) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{b, _}:
      Sd.Name.is_eq([b], [Sd.Byte.from_u32(82)])

# an error reply claims nothing
def not_rows(-A: Type, +why: X.Bytes, -tail: X.Bytes, e: {Dm.Put.err(why) == Con{Sd.Byte.from_u32(82), tail} : X.Bytes}) -> A:
  +h : {False{} == True{} : Bool} = Equal.cong(X.Bytes, Bool, z => first_is_rows(z), Dm.Put.err(why), Con{Sd.Byte.from_u32(82), tail}, e)
  Empty.absurd(A, (%Equal.sym(Bool, False{}, True{}, h) : is_true(_); Unit{} : Empty))

def claim_err(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, +why: X.Bytes) -> Claim(sc, is_synth, target, files, Dm.Put.err(why)):
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      tail => e => not_rows(Sigma<List<&2, Bk.Def>, ds => Sigma<{Sp.Spec.book(files, Sp.Spec.roots(files)) == Some{ds} : Maybe<&2, List<&2, Bk.Def>>}, _ => Sigma<{Sp.Spec.native(L.Fresh(files, Sp.Spec.roots(files))) == True{} : Bool}, _ => Sp.Spec.Told(Dm.Put.err(why), Sl.Defs.names(ds), Sp.Spec.Good(ds))>>>, why, tail, e)
    case Dm.Scope.all{} True{}:
      Unit{}
    case Dm.Scope.def{} _:
      Unit{}
    case Dm.Scope.file{} _:
      Unit{}
    case Dm.Scope.cone{} True{}:
      Unit{}
    case Dm.Scope.cone{} False{}:
      tail => e => not_rows(Sigma<List<&2, Bk.Def>, ds => Sigma<List<&2, X.Bytes>, roots => Sigma<{Sp.Spec.book(files, roots) == Some{ds} : Maybe<&2, List<&2, Bk.Def>>}, _ =>
        Sigma<List<&2, X.Bytes>, ks => Sp.Spec.Told(Dm.Put.err(why), ks, Sp.Spec.Part(ds, ks, Sp.Spec.kernel(ds, target)))>>>>, why, tail, e)

# Sessions and kept engines
# -------------------------

def end_rep(sess: F.Session<B.Kept>, +i: D.Instance, +batch: List<&2, D.Question>, h: Serves(sess, i, batch)) -> Ssp.Kept.Represents(B.Kept, Dm.Check.end_kept(Dm.Check.end(sess)), i):
  match sess h:
    case F.Session{V.Session{_, _, _, _, _}, _, _} Tuple{Ssp.Serves.Of{r, _, _}, hs}:
      Tuple{r, hs}

# the kept engine that the cursor gives back, and what holds of it: one look at the session gives both
def with_reclaimed(cur: Dm.Cursor, sk: Maybe<&1, F.Kept<B.Kept>>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>, h: Sk.of(cur, sk, sd, so),
  -R: Maybe<&1, F.Kept<B.Kept>> -> Type, k: @s: Maybe<&1, F.Kept<B.Kept>> -> SkOpt.Ok(s, sd, so) -> R(s)) -> R(Dm.Cursor.reclaim(cur, sk)):
  match cur h:
    case Dm.Cursor.check{F.Session{V.Session{c, _, _, _, _}, held, st}, _, _, _, _} Tuple{batch, Tuple{Ssp.Serves.Of{r, _, _}, hs}}:
      k(Some{F.Kept{c, held, st}}, Tuple{r, hs})
    case Dm.Cursor.none{} h:
      k(sk, h)
    case Dm.Cursor.suggest{_, _} h:
      k(sk, h)

def next_serves(sess: F.Session<B.Kept>, +i: D.Instance, +batch: List<&2, D.Question>, fuel: U32, limits: Contract.Limits,
  x: Contract.Solved<V.Page, F.Session<B.Kept>>, -s0: F.Session<B.Kept>, -R: Pg.Solved(B.Kept) -> Type,
  h: Me.Out(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, batch, Contract.ImpliedVerdict.Nothing{}, s0, fuel, limits, x),
  k: @page: V.Page -> @sess: F.Session<B.Kept> -> @left: U32 -> @done: Bool -> Serves(sess, i, batch) -> R(Contract.Solved{page, sess, left, done})) -> R(x):
  match x h:
    case Contract.Solved{page, s1, left, done} Tuple{_, Tuple{serves, _}}:
      k(page, s1, left, done, serves)

# The part of a book that the target reaches
# -----------------------------------------

# ks has k, k is a def of ds, and the part of ds with the names ks names nothing outside of it
def Closed(+ds: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +k: X.Bytes) -> Data:
  Sigma<&2, &2, {Th.Names.has(ks, k) == True{} : Bool}, _ => Sigma<&2, &2, {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool}, _ =>
    {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}>>

def Holds(asked: Maybe<&2, List<&2, X.Bytes>>, +ds: List<&2, Bk.Def>, +k: X.Bytes) -> Data:
  match asked:
    case None{}:
      Unit
    case Some{ks}:
      Closed(ds, ks, k)

def Cone.Facts(+files: L.Files, asked: Maybe<&2, List<&2, X.Bytes>>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>, +k: X.Bytes) -> Data:
  Sigma<&2, &2, {so == Nil{} : List<&2, X.Bytes>}, _ => Sigma<&2, &2, List<&2, X.Bytes>, roots =>
    Sigma<&2, &2, {Emit.book(files, roots) == Dm.Emitted.ok{sd} : Dm.Emitted}, _ => Holds(asked, sd, k)>>>

def and2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +ab: {a == c : Bool}, +cd: {b == d : Bool}) -> {Bool.and(a, b) == Bool.and(c, d) : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(c, b), Bool.and(c, d), Equal.cong(Bool, Bool, z => Bool.and(z, b), a, c, ab), Equal.cong(Bool, Bool, z => Bool.and(c, z), b, d, cd))

def and_assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a && b && c is read from the left
def and3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +ad: {a == d : Bool}, +be: {b == e : Bool}, +cf: {c == f : Bool})
  -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(d, e), f) : Bool}:
  Equal.trans(Bool, Bool.and(a, Bool.and(b, c)), Bool.and(d, Bool.and(e, f)), Bool.and(Bool.and(d, e), f), and2(a, Bool.and(b, c), d, Bool.and(e, f), ad, and2(b, c, e, f, be, cf)), and_assoc(d, e, f))

def inside(t: Bk.Term, +ks: List<&2, X.Bytes>) -> {Dm.Term.inside(t, V.Marks.of(ks)) == Sl.Term.within(t, ks) : Bool}:
  match t:
    case Bk.Term.Ref{k}:
      Ck.marks(ks, k)
    case Bk.Term.Ann{+x, +T}:
      and2(Dm.Term.inside(x, V.Marks.of(ks)), Dm.Term.inside(T, V.Marks.of(ks)), Sl.Term.within(x, ks), Sl.Term.within(T, ks), inside(x, ks), inside(T, ks))
    case Bk.Term.Let{_, +v, +f}:
      and2(Dm.Term.inside(v, V.Marks.of(ks)), Dm.Term.inside(f, V.Marks.of(ks)), Sl.Term.within(v, ks), Sl.Term.within(f, ks), inside(v, ks), inside(f, ks))
    case Bk.Term.Typ{q}:
      inside(q, ks)
    case Bk.Term.Min{+a, +b}:
      and2(Dm.Term.inside(a, V.Marks.of(ks)), Dm.Term.inside(b, V.Marks.of(ks)), Sl.Term.within(a, ks), Sl.Term.within(b, ks), inside(a, ks), inside(b, ks))
    case Bk.Term.All{_, +A, +B}:
      and2(Dm.Term.inside(A, V.Marks.of(ks)), Dm.Term.inside(B, V.Marks.of(ks)), Sl.Term.within(A, ks), Sl.Term.within(B, ks), inside(A, ks), inside(B, ks))
    case Bk.Term.Lam{_, f}:
      inside(f, ks)
    case Bk.Term.App{_, +f, +x}:
      and2(Dm.Term.inside(f, V.Marks.of(ks)), Dm.Term.inside(x, V.Marks.of(ks)), Sl.Term.within(f, ks), Sl.Term.within(x, ks), inside(f, ks), inside(x, ks))
    case Bk.Term.Sig{_, +A, +B}:
      and2(Dm.Term.inside(A, V.Marks.of(ks)), Dm.Term.inside(B, V.Marks.of(ks)), Sl.Term.within(A, ks), Sl.Term.within(B, ks), inside(A, ks), inside(B, ks))
    case Bk.Term.Tup{_, +a, +b}:
      and2(Dm.Term.inside(a, V.Marks.of(ks)), Dm.Term.inside(b, V.Marks.of(ks)), Sl.Term.within(a, ks), Sl.Term.within(b, ks), inside(a, ks), inside(b, ks))
    case Bk.Term.Prj{h}:
      inside(h, ks)
    case Bk.Term.Mat{_, +h, +m}:
      and2(Dm.Term.inside(h, V.Marks.of(ks)), Dm.Term.inside(m, V.Marks.of(ks)), Sl.Term.within(h, ks), Sl.Term.within(m, ks), inside(h, ks), inside(m, ks))
    case Bk.Term.Eql{+a, +b, +T}:
      and3(Dm.Term.inside(a, V.Marks.of(ks)), Dm.Term.inside(b, V.Marks.of(ks)), Dm.Term.inside(T, V.Marks.of(ks)), Sl.Term.within(a, ks), Sl.Term.within(b, ks), Sl.Term.within(T, ks),
        inside(a, ks), inside(b, ks), inside(T, ks))
    case Bk.Term.Rwt{+e, +P, +f}:
      and3(Dm.Term.inside(e, V.Marks.of(ks)), Dm.Term.inside(P, V.Marks.of(ks)), Dm.Term.inside(f, V.Marks.of(ks)), Sl.Term.within(e, ks), Sl.Term.within(P, ks), Sl.Term.within(f, ks),
        inside(e, ks), inside(P, ks), inside(f, ks))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def within_if(b: Bool, +k: X.Bytes, +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +marked: Bool, +em: {marked == b : Bool},
  +ht: {Bool.or(Bool.not(marked), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))) == True{} : Bool}, +more: {Sl.Defs.within(rest, ks) == True{} : Bool})
  -> {Sl.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, rest), ks) == True{} : Bool}:
  match b:
    case False{}:
      more
    case True{}:
      +both : {Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)) == True{} : Bool} = (%em : {Bool.or(Bool.not(_), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))) == True{} : Bool}; ht)
      +a = bool_and_l(Sl.Term.within(T, ks), Sl.Term.within(v, ks), both)
      +c = bool_and_r(Sl.Term.within(T, ks), Sl.Term.within(v, ks), both)
      bool_and_mk(Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks)), Sl.Defs.within(rest, ks), bool_and_mk(Sl.Term.within(T, ks), Sl.Term.within(v, ks), a, c), more)

# closed by the marks of ks is closed by ks
def closed_within(ds: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +h: {Dm.Defs.closed(ds, V.Marks.of(ks)) == True{} : Bool}) -> {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      +s = V.Marks.of(ks)
      +here = Bool.or(Bool.not(Y.Marks.has(k, s)), Bool.and(Dm.Term.inside(T, s), Dm.Term.inside(v, s)))
      +h1 = bool_and_l(here, Dm.Defs.closed(rest, s), h)
      +h2 = bool_and_r(here, Dm.Defs.closed(rest, s), h)
      +ht : {Bool.or(Bool.not(Y.Marks.has(k, s)), Bool.and(Sl.Term.within(T, ks), Sl.Term.within(v, ks))) == True{} : Bool} =
        (%and2(Dm.Term.inside(T, s), Dm.Term.inside(v, s), Sl.Term.within(T, ks), Sl.Term.within(v, ks), inside(T, ks), inside(v, ks)) : {Bool.or(Bool.not(Y.Marks.has(k, s)), _) == True{} : Bool}; h1)
      within_if(Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(rest, ks), ks, Y.Marks.has(k, s), Ck.marks(ks, k), ht, closed_within(rest, ks, h2))

def or_right(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or_map(a: Bool, +b: Bool, +c: Bool, h: {Bool.or(a, b) == True{} : Bool}, f: @p: {b == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def out_has_if(b: Bool, +k: X.Bytes, +T: Bk.Term, +v: Bk.Term, +o: Bool, +out: List<&2, Bk.Def>, +j: X.Bytes, +tail: Bool,
  h: {Th.Names.has(Sl.Defs.names(Bool.pick(List<&2, Bk.Def> -> List<&2, Bk.Def>, b, r => r, r => Con{Bk.Def{k, T, v, o}, r})(out)), j) == True{} : Bool},
  ih: @p: {Th.Names.has(Sl.Defs.names(out), j) == True{} : Bool} -> {tail == True{} : Bool})
  -> {Bool.or(Sd.Name.is_eq(k, j), tail) == True{} : Bool}:
  match b:
    case True{}:
      or_right(Sd.Name.is_eq(k, j), tail, ih(h))
    case False{}:
      or_map(Sd.Name.is_eq(k, j), Th.Names.has(Sl.Defs.names(out), j), tail, h, ih)

# a name of a def that was left in is a name of a def
def out_has(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +j: X.Bytes, h: {Th.Names.has(Sl.Defs.names(Gp.Defs.out(ds, s)), j) == True{} : Bool}) -> {Th.Names.has(Sl.Defs.names(ds), j) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      out_has_if(Y.Marks.has(k, s), k, T, v, o, Gp.Defs.out(rest, s), j, Th.Names.has(Sl.Defs.names(rest), j), h, p => out_has(rest, s, j, p))

def cone_check(b: Bool, +ks: List<&2, X.Bytes>, +ds: List<&2, Bk.Def>, +k: X.Bytes, +eb: {b == Bool.and(Y.Marks.has(k, V.Marks.of(ks)), Dm.Defs.closed(ds, V.Marks.of(ks))) : Bool},
  named: @p: {Th.Names.has(ks, k) == True{} : Bool} -> {Th.Names.has(Sl.Defs.names(ds), k) == True{} : Bool})
  -> Holds(Bool.pick(Maybe<&2, List<&2, X.Bytes>>, b, Some{ks}, None{}), ds, k):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +e : {Bool.and(Y.Marks.has(k, V.Marks.of(ks)), Dm.Defs.closed(ds, V.Marks.of(ks))) == True{} : Bool} = Equal.sym(Bool, True{}, Bool.and(Y.Marks.has(k, V.Marks.of(ks)), Dm.Defs.closed(ds, V.Marks.of(ks))), eb)
      +hm = bool_and_l(Y.Marks.has(k, V.Marks.of(ks)), Dm.Defs.closed(ds, V.Marks.of(ks)), e)
      +hc = bool_and_r(Y.Marks.has(k, V.Marks.of(ks)), Dm.Defs.closed(ds, V.Marks.of(ks)), e)
      +hk : {Th.Names.has(ks, k) == True{} : Bool} = Equal.trans(Bool, Th.Names.has(ks, k), Y.Marks.has(k, V.Marks.of(ks)), True{}, Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Ck.marks(ks, k)), hm)
      Tuple{hk, Tuple{named(hk), closed_within(ds, ks, hc)}}

# the names that the server asks for check cone are a closed part with the target
def cone_holds(+k: X.Bytes, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Holds(Dm.Cone.names(k, ds, t), ds, k):
  +s = V.Marks.of(Dm.Cone.spare(k, ds, t))
  +ks = Sl.Defs.names(Gp.Defs.out(ds, s))
  cone_check(Bool.and(Y.Marks.has(k, V.Marks.of(ks)), Dm.Defs.closed(ds, V.Marks.of(ks))), ks, ds, k, {==}, p => out_has(ds, s, k, p))

def said_at(e: Bool, +x: X.Bytes, +rest: List<&2, X.Bytes>, +j: X.Bytes, +c: V.Compiled, +room: Bool, +ee: {Sd.Name.is_eq(x, j) == e : Bool},
  +hj: {Bool.or(e, Th.Names.has(rest, j)) == True{} : Bool},
  +here: Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(x), room) == V.Say.found{told} : V.Say}>,
  later: @p: {Th.Names.has(rest, j) == True{} : Bool} -> Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(j), room) == V.Say.found{told} : V.Say}>)
  -> Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(j), room) == V.Say.found{told} : V.Say}>:
  match e:
    case True{}:
      +exj : {x == j : X.Bytes} = Np.name.eq(x, j, ee)
      %exj : Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(_), room) == V.Say.found{told} : V.Say}>
      here
    case False{}:
      later(hj)

def said_of(ks: List<&2, X.Bytes>, +j: X.Bytes, +c: V.Compiled, +room: Bool, +hj: {Th.Names.has(ks, j) == True{} : Bool}, +h: AllSay(ks, c, room))
  -> Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(j), room) == V.Say.found{told} : V.Say}>:
  match ks:
    case Nil{}:
      false_eq_true(Sigma<&2, &2, Maybe<&2, List<&2, Bk.Term>>, told => {V.Say.of(c, Dm.Check.question(j), room) == V.Say.found{told} : V.Say}>, hj)
    case Con{+x, +rest}:
      said_at(Sd.Name.is_eq(x, j), x, rest, j, c, room, {==}, hj, say_head(x, rest, c, room, h), p => said_of(rest, j, c, room, p, say_tail(x, rest, c, room, h)))

# each def of the part is found: it was asked, so its answer is there
def founds_part(js: List<&2, X.Bytes>, +ds: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +c: V.Compiled, +room: Bool, +r: Ssp.Represents(c, D.Instance{ds, Nil{}}), +h: AllSay(ks, c, room),
  +sub: {Th.Names.within(js, ks) == True{} : Bool}, +closed: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}) -> W.Defs.Found(D.Defs.keep(ds, ks), js):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +hj = bool_and_l(Th.Names.has(ks, j), Th.Names.within(rest, ks), sub)
      found = part_def(ds, j, ks, hj, closed, one_from(ds, j, c, room, r, said_of(ks, j, c, room, hj, h)))
      founds_cons(D.Defs.keep(ds, ks), j, rest, found, founds_part(rest, ds, ks, c, room, r, h, bool_and_r(Th.Names.has(ks, j), Th.Names.within(rest, ks), sub), closed))

def part_of(+ds: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +k: X.Bytes, +holds: Closed(ds, ks, k), +c: V.Compiled, +room: Bool, +r: Ssp.Represents(c, D.Instance{ds, Nil{}}), +h: AllSay(ks, c, room))
  -> Sp.Spec.Part(ds, ks, k):
  (+hk, (+hn, +closed)) = holds
  Tuple{hk, Tuple{hn, Tuple{closed, Wh.whole()(D.Defs.keep(ds, ks), founds_part(Sl.Defs.names(D.Defs.keep(ds, ks)), ds, ks, c, room, r, h, Oe.names_keep(ds, ks), closed))}}}

# The reply of a check
# --------------------

# what the finish of a check needs to know for the claim of its reply
def Wit(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, +names: List<&2, X.Bytes>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>, +done: Bool, +m: Nat, +room: Bool, page: V.Page) -> Data:
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      Sigma<&2, &2, {names == Sl.Defs.names(sd) : List<&2, X.Bytes>}, _ =>
        Sigma<&2, &2, {Emit.book(files, Sp.Spec.roots(files)) == Dm.Emitted.ok{sd} : Dm.Emitted}, _ => Sigma<&2, &2, {Sp.Spec.native(L.Fresh(files, Sp.Spec.roots(files))) == True{} : Bool}, _ =>
          Sigma<&2, &2, {so == Nil{} : List<&2, X.Bytes>}, _ => Full.at(done, D.Instance{sd, so}, Dm.Check.batch(names), m, room, page)>>>>
    case Dm.Scope.cone{} False{}:
      Sigma<&2, &2, Cone.Facts(files, Some{names}, sd, so, Dm.Kernel.name(target, Dm.Defs.trie(sd, Nm.Trie.empty{}))), _ => Full.at(done, D.Instance{sd, so}, Dm.Check.batch(names), m, room, page)>
    case _ _:
      Unit

def reply_of(+done: Bool, +left: U32, +spent: U32, +rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>) -> X.Bytes:
  Dm.Put(82, Dm.Put.bool(done, Dm.Put.u32(left, Dm.Put.u32(spent, Dm.Put.u32(U32.from_nat(List.length(&2, Sl.Row, rows)), Dm.Put.rows.go(rows, keys, Nil{}))))))

def reply_is(+done: Bool, +left: U32, +spent: U32, +rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>) -> {reply_of(done, left, spent, rows, keys) == Sp.Spec.reply(done, left, spent, of_rows(rows, keys)) : X.Bytes}:
  %Equal.sym(Nat, List.length(&2, Sp.Spec.Row, of_rows(rows, keys)), List.length(&2, Sl.Row, rows), len_of_rows(rows, keys)) : {reply_of(done, left, spent, rows, keys) == Con{Sd.Byte.from_u32(82), Con{Sd.Byte.from_u32(Bool.pick(U32, done, 1, 0)), Sp.Spec.u32(left, Sp.Spec.u32(spent, Sp.Spec.u32(U32.from_nat(_), Sp.Spec.rows(of_rows(rows, keys), Nil{}))))}} : X.Bytes}
  %rows_bytes(rows, keys) : {reply_of(done, left, spent, rows, keys) == Con{Sd.Byte.from_u32(82), Con{Sd.Byte.from_u32(Bool.pick(U32, done, 1, 0)), Sp.Spec.u32(left, Sp.Spec.u32(spent, Sp.Spec.u32(U32.from_nat(List.length(&2, Sl.Row, rows)), _)))}} : X.Bytes}
  {==}

# the rows of a done page name the names asked, and when each is found, what follows from the answers holds
def Rowed(+page: V.Page, +ks: List<&2, X.Bytes>, G: Type) -> Type:
  Sigma<{Sp.Spec.names(of_rows(V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), ks, 0n, ks))) == ks : List<&2, X.Bytes>}, _ =>
    Sp.Spec.all_found(of_rows(V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), ks, 0n, ks))) -> G>

def From.answers(+sd: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +room: Bool, -G: Type) -> Type:
  @+c: V.Compiled -> @r: Ssp.Represents(c, D.Instance{sd, Nil{}}) -> @h: AllSay(ks, c, room) -> G

def done_rows(+sd: List<&2, Bk.Def>, +ks: List<&2, X.Bytes>, +m: Nat, +room: Bool, page: V.Page, full: Full(D.Instance{sd, Nil{}}, Dm.Check.batch(ks), m, room, page),
  -G: Type, good: From.answers(sd, ks, room, G)) -> Rowed(page, ks, G):
  (+c, (r, (ep, +ed))) = full
  +rows = V.Says.rows(V.Says.of(m, Dm.Check.batch(ks), c, room), 0n)
  %Equal.sym(V.Page, page, V.Page{0n, V.Says.of(m, Dm.Check.batch(ks), c, room)}, ep) : Rowed(_, ks, G)
  %Equal.sym(List<&2, X.Bytes>, Dm.Rows.names(rows, ks, 0n, ks), ks, keys_all(ks, m, c, room, ed)) : Sigma<{Sp.Spec.names(of_rows(rows, _)) == ks : List<&2, X.Bytes>}, _ => Sp.Spec.all_found(of_rows(rows, _)) -> G>
  Tuple{names_of(ks, m, c, room, 0n, ed), f => good(c, r, found_all(ks, m, c, room, 0n, ed, f))}

# when the check is done, the rows name each name asked
def told_done(+sd: List<&2, Bk.Def>, +m: Nat, +room: Bool, +page: V.Page, +names: List<&2, X.Bytes>, +ks: List<&2, X.Bytes>, +so: List<&2, X.Bytes>, done: Bool,
  +en: {names == ks : List<&2, X.Bytes>}, +eo: {so == Nil{} : List<&2, X.Bytes>}, hd: {done == True{} : Bool}, full: Full.at(done, D.Instance{sd, so}, Dm.Check.batch(names), m, room, page),
  -G: Type, good: From.answers(sd, ks, room, G))
  -> Sigma<{Sp.Spec.names(of_rows(V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), names, 0n, names))) == ks : List<&2, X.Bytes>}, _ =>
       Sp.Spec.all_found(of_rows(V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), names, 0n, names))) -> G>:
  +f = full_done(done, D.Instance{sd, so}, Dm.Check.batch(names), m, room, page, hd, full)
  %Equal.sym(List<&2, X.Bytes>, names, ks, en) : Sigma<{Sp.Spec.names(of_rows(V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), _, 0n, _))) == ks : List<&2, X.Bytes>}, _ => Sp.Spec.all_found(of_rows(V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), _, 0n, _))) -> G>
  done_rows(sd, ks, m, room, page,
    (%eo : Full(D.Instance{sd, _}, Dm.Check.batch(ks), m, room, page)
     %en : Full(D.Instance{sd, so}, Dm.Check.batch(_), m, room, page)
     f), G, good)

def claim_rows(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, +names: List<&2, X.Bytes>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>, +done: Bool, +m: Nat, +room: Bool, +page: V.Page, +left: U32, +spent: U32, +said: X.Bytes,
  es: {said == reply_of(done, left, spent, V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), names, 0n, names)) : X.Bytes}, w: Wit(sc, is_synth, target, files, names, sd, so, done, m, room, page))
  -> Claim(sc, is_synth, target, files, said):
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      (+en, (+eb, (+nat, (+eo, full)))) = w
      +rows = V.Page.rows(page)
      +keys = Dm.Rows.names(rows, names, 0n, names)
      tail => _ => Tuple{sd, Tuple{book_of(files, Sp.Spec.roots(files), sd, eb), Tuple{nat, Tuple{done, Tuple{left, Tuple{spent, Tuple{of_rows(rows, keys), Tuple{
        Equal.trans(X.Bytes, said, reply_of(done, left, spent, rows, keys), Sp.Spec.reply(done, left, spent, of_rows(rows, keys)), es, reply_is(done, left, spent, rows, keys)),
        hd => told_done(sd, m, room, page, names, Sl.Defs.names(sd), so, done, en, eo, hd, full, Sp.Spec.Good(sd), c => r => h => good_all(sd, c, room, r, h))}}}}}}}}
    case Dm.Scope.all{} True{}:
      Unit{}
    case Dm.Scope.def{} _:
      Unit{}
    case Dm.Scope.file{} _:
      Unit{}
    case Dm.Scope.cone{} True{}:
      Unit{}
    case Dm.Scope.cone{} False{}:
      (facts, full) = w
      (+eo, (+roots, (+eb, holds0))) = facts
      +rows = V.Page.rows(page)
      +keys = Dm.Rows.names(rows, names, 0n, names)
      +k = Sp.Spec.kernel(sd, target)
      +holds : Closed(sd, names, k) = (%kernel_is(sd, target) : Closed(sd, names, _); holds0)
      tail => _ => Tuple{sd, Tuple{roots, Tuple{book_of(files, roots, sd, eb), Tuple{names, Tuple{done, Tuple{left, Tuple{spent, Tuple{of_rows(rows, keys), Tuple{
        Equal.trans(X.Bytes, said, reply_of(done, left, spent, rows, keys), Sp.Spec.reply(done, left, spent, of_rows(rows, keys)), es, reply_is(done, left, spent, rows, keys)),
        hd => told_done(sd, m, room, page, names, names, so, done, {==}, eo, hd, full, Sp.Spec.Part(sd, names, k), c => r => h => part_of(sd, names, k, holds, c, room, r, h))}}}}}}}}}

# The finish of a check
# ---------------------

def claim_synth(sc: Dm.Scope, +target: X.Bytes, +files: L.Files, -said: X.Bytes) -> Claim(sc, True{}, target, files, said):
  match sc:
    case Dm.Scope.all{}:
      Unit{}
    case Dm.Scope.def{}:
      Unit{}
    case Dm.Scope.file{}:
      Unit{}
    case Dm.Scope.cone{}:
      Unit{}

def claim_reply(is_synth: Bool, sc: Dm.Scope, +files: L.Files, +names: List<&2, X.Bytes>, +target: X.Bytes, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>, +done: Bool, +m: Nat, +room: Bool, +page: V.Page, +left: U32, +spent: U32,
  w: Wit(sc, is_synth, target, files, names, sd, so, done, m, room, page))
  -> Claim(sc, is_synth, target, files, Bool.pick(X.Bytes, is_synth, Dm.Put.synth.row(V.Page.rows(page), target, done, left, spent),
       reply_of(done, left, spent, V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), names, 0n, names)))):
  match is_synth:
    case True{}:
      claim_synth(sc, target, files, Dm.Put.synth.row(V.Page.rows(page), target, done, left, spent))
    case False{}:
      claim_rows(sc, False{}, target, files, names, sd, so, done, m, room, page, left, spent, reply_of(done, left, spent, V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), names, 0n, names)), {==}, w)

def Serves.of(sess: F.Session<B.Kept>, meta: Dm.Meta, +batch: List<&2, D.Question>) -> Type:
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Serves(sess, D.Instance{sd, so}, batch)

def done_ok(done: Bool, +reply: X.Bytes, meta: Dm.Meta, sess: F.Session<B.Kept>, +names: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +given: U32, +sc: Dm.Scope, +files: L.Files,
  +batch: List<&2, D.Question>, +core: Core(files, meta), serves: Serves.of(sess, meta, batch), claim: Claim(sc, is_synth, target, files, reply))
  -> Post(sc, is_synth, target, files, Dm.Check.finish_done(done, reply, meta, sess, names, target, is_synth, given)):
  match done meta:
    case True{} Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Tuple{Tuple{core, end_rep(sess, D.Instance{sd, so}, batch, serves)}, claim}
    case False{} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{Tuple{core, Tuple{batch, serves}}, claim}

def Wit.of(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, +names: List<&2, X.Bytes>, meta: Dm.Meta, +done: Bool, +m: Nat, +room: Bool, +page: V.Page) -> Data:
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Wit(sc, is_synth, target, files, names, sd, so, done, m, room, page)

def cost_ok(cp: Dm.CostPair, meta: Dm.Meta, sh1: Nm.Trie<List<&2, Sl.Hint>>, sess: F.Session<B.Kept>, +page: V.Page, +names: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +given: U32, +left: U32, +spent: U32, +done: Bool,
  +sc: Dm.Scope, +files: L.Files, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, +core: Core(files, meta), serves: Serves.of(sess, meta, batch), w: Wit.of(sc, is_synth, target, files, names, meta, done, m, room, page))
  -> Post(sc, is_synth, target, files, Dm.Check.finish_cost(cp, meta, sh1, sess, V.Page.rows(page), Dm.Rows.names(V.Page.rows(page), names, 0n, names), names, target, is_synth, given, left, spent, done)):
  match cp meta:
    case Dm.CostPair{+cs1, +cn1} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, _, _, _, +en, +ed, +et, +el, +rev}:
      +rows = V.Page.rows(page)
      +keys = Dm.Rows.names(rows, names, 0n, names)
      done_ok(done, Bool.pick(X.Bytes, is_synth, Dm.Put.synth.row(rows, target, done, left, spent), reply_of(done, left, spent, rows, keys)),
        Dm.Meta{k, kp, sd, st, so, sr, sh1, cs1, cn1, en, ed, et, el, rev}, sess, names, target, is_synth, given, sc, files, batch, core, serves,
        claim_reply(is_synth, sc, files, names, target, sd, so, done, m, room, page, left, spent, w))

def finish_ok(+page: V.Page, sess: F.Session<B.Kept>, +left: U32, +done: Bool, meta: Dm.Meta, +names: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +given: U32,
  +sc: Dm.Scope, +files: L.Files, +batch: List<&2, D.Question>, +m: Nat, +room: Bool, +core: Core(files, meta), serves: Serves.of(sess, meta, batch), w: Wit.of(sc, is_synth, target, files, names, meta, done, m, room, page))
  -> Post(sc, is_synth, target, files, Dm.Check.finish(Contract.Solved{page, sess, left, done}, meta, names, target, is_synth, given)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +rows = V.Page.rows(page)
      +spent = Bool.pick(U32, U32.is_ge(given, left), U32.sub(given, left), 0)
      +keys = Dm.Rows.names(rows, names, 0n, names)
      +sh1 = Dm.Hints.store(rows, keys, sh)
      cost_ok(Dm.Cost.track(cs, cn, target, given, left), Dm.Meta{k, kp, sd, st, so, sr, sh1, cs, cn, en, ed, et, el, rev}, sh1, sess, page, names, target, is_synth, given, left, spent, done,
        sc, files, batch, m, room, core, serves, w)

# The check from the kept engine
# ------------------------------

# what the names asked must be for the claim of the reply
def Facts(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, asked: Maybe<&2, List<&2, X.Bytes>>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>) -> Data:
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      Sigma<&2, &2, {asked == Some{Sl.Defs.names(sd)} : Maybe<&2, List<&2, X.Bytes>>}, _ =>
        Sigma<&2, &2, {Emit.book(files, Sp.Spec.roots(files)) == Dm.Emitted.ok{sd} : Dm.Emitted}, _ => Sigma<&2, &2, {Sp.Spec.native(L.Fresh(files, Sp.Spec.roots(files))) == True{} : Bool}, _ => {so == Nil{} : List<&2, X.Bytes>}>>>
    case Dm.Scope.cone{} False{}:
      Cone.Facts(files, asked, sd, so, Dm.Kernel.name(target, Dm.Defs.trie(sd, Nm.Trie.empty{})))
    case _ _:
      Unit

def Facts.of(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, asked: Maybe<&2, List<&2, X.Bytes>>, meta: Dm.Meta) -> Data:
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Facts(sc, is_synth, target, files, asked, sd, so)

def Rep.of(sk: F.Kept<B.Kept>, meta: Dm.Meta) -> Type:
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Ssp.Kept.Represents(B.Kept, sk, D.Instance{sd, so})

def wit_ok(sc: Dm.Scope, is_synth: Bool, +target: X.Bytes, +files: L.Files, +names: List<&2, X.Bytes>, +sd: List<&2, Bk.Def>, +so: List<&2, X.Bytes>, +done: Bool, +m: Nat, +room: Bool, +page: V.Page,
  facts: Facts(sc, is_synth, target, files, Some{names}, sd, so), full: Full.at(done, D.Instance{sd, so}, Dm.Check.batch(names), m, room, page))
  -> Wit(sc, is_synth, target, files, names, sd, so, done, m, room, page):
  match sc is_synth:
    case Dm.Scope.all{} False{}:
      (en, (eb, (nat, eo))) = facts
      Tuple{some_inj(List<&2, X.Bytes>, names, Sl.Defs.names(sd), en), Tuple{eb, Tuple{nat, Tuple{eo, full}}}}
    case Dm.Scope.all{} True{}:
      Unit{}
    case Dm.Scope.def{} _:
      Unit{}
    case Dm.Scope.file{} _:
      Unit{}
    case Dm.Scope.cone{} True{}:
      Unit{}
    case Dm.Scope.cone{} False{}:
      Tuple{facts, full}

def Paged.of(meta: Dm.Meta, +names: List<&2, X.Bytes>, +m: Nat, +room: Bool, page: V.Page, sess: F.Session<B.Kept>, +done: Bool) -> Type:
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      Paged(D.Instance{sd, so}, Dm.Check.batch(names), m, room, page, sess, done)

def paged_ok(+page: V.Page, sess: F.Session<B.Kept>, +left: U32, +done: Bool, meta: Dm.Meta, +names: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +given: U32,
  +sc: Dm.Scope, +files: L.Files, +m: Nat, +room: Bool, +core: Core(files, meta), facts: Facts.of(sc, is_synth, target, files, Some{names}, meta), h: Paged.of(meta, names, m, room, page, sess, done))
  -> Post(sc, is_synth, target, files, Dm.Check.finish(Contract.Solved{page, sess, left, done}, meta, names, target, is_synth, given)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (serves, (full, _)) = h
      finish_ok(page, sess, left, done, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, names, target, is_synth, given, sc, files, Dm.Check.batch(names), m, room, core, serves,
        wit_ok(sc, is_synth, target, files, names, sd, so, done, m, room, page, facts, full))

def run_ok(sk: F.Kept<B.Kept>, meta: Dm.Meta, +names: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +fuel: U32, +sc: Dm.Scope, +files: L.Files,
  +core: Core(files, meta), facts: Facts.of(sc, is_synth, target, files, Some{names}, meta), rep: Rep.of(sk, meta))
  -> Post(sc, is_synth, target, files, Dm.Check.run_on(sk, meta, names, target, is_synth, fuel)):
  match sk meta:
    case F.Kept{c, held, st} Dm.Meta{+k, +kp, +sd, +st0, +so, +sr, sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (+r, hs) = rep
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st0, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +batch = Dm.Check.batch(names)
      +i : D.Instance = D.Instance{sd, so}
      +a = U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1)
      +w = Bool.pick(U32, is_synth, 1, 0)
      +limits : Contract.Limits = Contract.Limits{a, w, 0, 0}
      +m = U32.to_nat(a)
      +room = Bool.not(U32.is_zero(w))
      page_full(c, held, batch, False{}, st, i, r, hs, fuel, a, w, 0, 0, {==},
        s => Post(sc, is_synth, target, files, Dm.Check.finish(Dm.Check.more_pages(2n, is_synth, s, limits), meta, names, target, is_synth, fuel)),
        page => sess => left => done => h => more_full(2n, is_synth, page, sess, left, done, batch, i, a, w, h,
          s => Post(sc, is_synth, target, files, Dm.Check.finish(s, meta, names, target, is_synth, fuel)),
          page2 => sess2 => left2 => done2 => h2 => paged_ok(page2, sess2, left2, done2, meta, names, target, is_synth, fuel, sc, files, m, room, core, facts, h2)))

def refused_ok(meta: Dm.Meta, sk: F.Kept<B.Kept>, +sc: Dm.Scope, +is_synth: Bool, +target: X.Bytes, +files: L.Files, +why: X.Bytes, +core: Core(files, meta), rep: Rep.of(sk, meta))
  -> Post(sc, is_synth, target, files, Dm.Turn.do{Dm.Put.err(why), Dm.Demand{meta, Some{sk}, Dm.Cursor.none{}}}):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{Tuple{core, rep}, claim_err(sc, is_synth, target, files, why)}

def ask_ok(asked: Maybe<&2, List<&2, X.Bytes>>, sk: F.Kept<B.Kept>, meta: Dm.Meta, +target: X.Bytes, +is_synth: Bool, +fuel: U32, +sc: Dm.Scope, +files: L.Files,
  +core: Core(files, meta), facts: Facts.of(sc, is_synth, target, files, asked, meta), rep: Rep.of(sk, meta))
  -> Post(sc, is_synth, target, files, Dm.Check.ask(asked, sk, meta, target, is_synth, fuel)):
  match asked:
    case Some{names}:
      run_ok(sk, meta, names, target, is_synth, fuel, sc, files, core, facts, rep)
    case None{}:
      refused_ok(meta, sk, sc, is_synth, target, files, X.Bytes.cat(target, X.Bytes.of(": expected a def of the book, and each def that it names")), core, rep)

# The check that asks the front again
# -----------------------------------

# what a check of all the defs has: its roots are the ones of the spec, and no hole is open
def Asks(sc: Dm.Scope, is_synth: Bool, +files: L.Files, +roots: List<&2, X.Bytes>, +open: List<&2, X.Bytes>) -> Data:
  match sc is_synth:
    case _ True{}:
      Unit
    case Dm.Scope.all{} False{}:
      Sigma<&2, &2, {roots == Sp.Spec.roots(files) : List<&2, X.Bytes>}, _ => {open == Nil{} : List<&2, X.Bytes>}>
    case _ False{}:
      {open == Nil{} : List<&2, X.Bytes>}

def book_is(+files: L.Files, +roots: List<&2, X.Bytes>, +is_synth: Bool, +target: X.Bytes) -> Dm.Emitted:
  Dm.Load.emit(L.Fresh(files, roots), False{}, Bool.not(is_synth), Bool.pick(Maybe<&2, X.Bytes>, is_synth, Some{target}, None{}))

def from_good(sc: Dm.Scope, is_synth: Bool, +files: L.Files, +roots: List<&2, X.Bytes>, +target: X.Bytes, +ds: List<&2, Bk.Def>, +open: List<&2, X.Bytes>,
  asks: Asks(sc, is_synth, files, roots, open), nat: Native(sc, is_synth, files, roots), eb: {book_is(files, roots, is_synth, target) == Dm.Emitted.ok{ds} : Dm.Emitted})
  -> From.Good(Dm.From.of(sc, is_synth), files, ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), Dm.Kernel.names(open, Dm.Defs.trie(ds, Nm.Trie.empty{}))):
  match sc is_synth:
    case Dm.Scope.all{} True{}:
      Unit{}
    case Dm.Scope.def{} True{}:
      Unit{}
    case Dm.Scope.file{} True{}:
      Unit{}
    case Dm.Scope.cone{} True{}:
      Unit{}
    case Dm.Scope.all{} False{}:
      (+er, +eo) = asks
      %Equal.sym(List<&2, X.Bytes>, open, Nil{}, eo) : Sigma<&2, &2, {Sp.Spec.native(L.Fresh(files, Sp.Spec.roots(files))) == True{} : Bool}, _ => From.Of(files, Sp.Spec.roots(files), ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), Dm.Kernel.names(_, Dm.Defs.trie(ds, Nm.Trie.empty{})))>
      Tuple{(%er : {Sp.Spec.native(L.Fresh(files, _)) == True{} : Bool}; nat), Tuple{(%er : {Emit.book(files, _) == Dm.Emitted.ok{ds} : Dm.Emitted}; eb), Tuple{{==}, {==}}}}
    case Dm.Scope.def{} False{}:
      %Equal.sym(List<&2, X.Bytes>, open, Nil{}, asks) : Sigma<&2, &2, List<&2, X.Bytes>, rs => From.Of(files, rs, ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), Dm.Kernel.names(_, Dm.Defs.trie(ds, Nm.Trie.empty{})))>
      Tuple{roots, Tuple{eb, Tuple{{==}, {==}}}}
    case Dm.Scope.file{} False{}:
      %Equal.sym(List<&2, X.Bytes>, open, Nil{}, asks) : Sigma<&2, &2, List<&2, X.Bytes>, rs => From.Of(files, rs, ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), Dm.Kernel.names(_, Dm.Defs.trie(ds, Nm.Trie.empty{})))>
      Tuple{roots, Tuple{eb, Tuple{{==}, {==}}}}
    case Dm.Scope.cone{} False{}:
      %Equal.sym(List<&2, X.Bytes>, open, Nil{}, asks) : Sigma<&2, &2, List<&2, X.Bytes>, rs => From.Of(files, rs, ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), Dm.Kernel.names(_, Dm.Defs.trie(ds, Nm.Trie.empty{})))>
      Tuple{roots, Tuple{eb, Tuple{{==}, {==}}}}

def facts_fresh(sc: Dm.Scope, is_synth: Bool, +files: L.Files, +roots: List<&2, X.Bytes>, +target: X.Bytes, +ds: List<&2, Bk.Def>, +open: List<&2, X.Bytes>,
  asks: Asks(sc, is_synth, files, roots, open), nat: Native(sc, is_synth, files, roots), eb: {book_is(files, roots, is_synth, target) == Dm.Emitted.ok{ds} : Dm.Emitted})
  -> Facts(sc, is_synth, target, files, Dm.Check.names(sc, roots, ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), target), ds, Dm.Kernel.names(open, Dm.Defs.trie(ds, Nm.Trie.empty{}))):
  match sc is_synth:
    case Dm.Scope.all{} True{}:
      Unit{}
    case Dm.Scope.def{} _:
      Unit{}
    case Dm.Scope.file{} _:
      Unit{}
    case Dm.Scope.cone{} True{}:
      Unit{}
    case Dm.Scope.cone{} False{}:
      %Equal.sym(List<&2, X.Bytes>, open, Nil{}, asks) : Cone.Facts(files, Dm.Check.names(Dm.Scope.cone{}, roots, ds, Dm.Defs.trie(ds, Nm.Trie.empty{}), target), ds, Dm.Kernel.names(_, Dm.Defs.trie(ds, Nm.Trie.empty{})), Dm.Kernel.name(target, Dm.Defs.trie(ds, Nm.Trie.empty{})))
      Tuple{{==}, Tuple{roots, Tuple{eb, cone_holds(Dm.Kernel.name(target, Dm.Defs.trie(ds, Nm.Trie.empty{})), ds, Dm.Defs.trie(ds, Nm.Trie.empty{}))}}}
    case Dm.Scope.all{} False{}:
      (+er, +eo) = asks
      %Equal.sym(List<&2, X.Bytes>, open, Nil{}, eo) : Sigma<&2, &2, {Some{Sl.Defs.names(ds)} == Some{Sl.Defs.names(ds)} : Maybe<&2, List<&2, X.Bytes>>}, _ => Sigma<&2, &2, {Emit.book(files, Sp.Spec.roots(files)) == Dm.Emitted.ok{ds} : Dm.Emitted}, _ => Sigma<&2, &2, {Sp.Spec.native(L.Fresh(files, Sp.Spec.roots(files))) == True{} : Bool}, _ => {Dm.Kernel.names(_, Dm.Defs.trie(ds, Nm.Trie.empty{})) == Nil{} : List<&2, X.Bytes>}>>>
      Tuple{{==}, Tuple{(%er : {Emit.book(files, _) == Dm.Emitted.ok{ds} : Dm.Emitted}; eb), Tuple{(%er : {Sp.Spec.native(L.Fresh(files, _)) == True{} : Bool}; nat), {==}}}}

def emitted_ok(em: Dm.Emitted, meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +roots: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +sc: Dm.Scope, +open: List<&2, X.Bytes>, +fuel: U32, +files: L.Files,
  +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta), +asks: Asks(sc, is_synth, files, roots, open), +nat: Native(sc, is_synth, files, roots), +eb: {book_is(files, roots, is_synth, target) == em : Dm.Emitted})
  -> Post(sc, is_synth, target, files, Dm.Check.with_emitted(em, meta, sk_opt, roots, target, is_synth, sc, open, fuel)):
  match em meta:
    case Dm.Emitted.err{+why} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{Tuple{core, hsk}, claim_err(sc, is_synth, target, files, why)}
    case Dm.Emitted.ok{+ds} Dm.Meta{+k, +kp, +old_ds, _, +old_open, _, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (+kg, (+ef, _)) = core
      +new_t = Dm.Defs.trie(ds, Nm.Trie.empty{})
      +kopen = Dm.Kernel.names(open, new_t)
      +meta1 : Dm.Meta = Dm.Meta{k, kp, ds, new_t, kopen, Dm.From.of(sc, is_synth), sh, cs, cn, en, ed, et, el, rev}
      with_sync_book(old_ds, old_open, sk_opt, ds, kopen, fuel, hsk,
        sk1 => Post(sc, is_synth, target, files, Dm.Check.ask(Dm.Check.names(sc, roots, ds, new_t, target), sk1, meta1, target, is_synth, fuel)),
        sk1 => rep => ask_ok(Dm.Check.names(sc, roots, ds, new_t, target), sk1, meta1, target, is_synth, fuel, sc, files,
          Tuple{kg, Tuple{ef, from_good(sc, is_synth, files, roots, target, ds, open, asks, nat, eb)}},
          facts_fresh(sc, is_synth, files, roots, target, ds, open, asks, nat, eb), rep))

# a check that says why not leaves the server as it was. ok: what holds when it goes on
def refused_or(why: Maybe<&2, X.Bytes>, meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, go: Dm.Meta -> Maybe<&1, F.Kept<B.Kept>> -> Dm.Turn, +sc: Dm.Scope, +is_synth: Bool, +target: X.Bytes,
  +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta),
  ok: @m: Dm.Meta -> @s: Maybe<&1, F.Kept<B.Kept>> -> @+c: Core(files, m) -> @h: Sk(Dm.Cursor.none{}, s, m) -> @n: {why == None{} : Maybe<&2, X.Bytes>} -> Post(sc, is_synth, target, files, go(m, s)))
  -> Post(sc, is_synth, target, files, Dm.Check.refused(why, meta, sk_opt, go)):
  match why:
    case Some{+w}:
      match meta:
        case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
          Tuple{Tuple{core, hsk}, claim_err(sc, is_synth, target, files, w)}
    case None{}:
      ok(meta, sk_opt, core, hsk, {==})

def native_got(sc: Dm.Scope, is_synth: Bool, +files: L.Files, +roots: List<&2, X.Bytes>, +open: List<&2, X.Bytes>, asks: Asks(sc, is_synth, files, roots, open), r: L.Res, +now: L.Files,
  +er: {L.Fresh(files, roots) == r : L.Res}, n: {Dm.Foreign.of(r, sc, now) == None{} : Maybe<&2, X.Bytes>}) -> Native(sc, is_synth, files, roots):
  match sc is_synth:
    case Dm.Scope.all{} True{}:
      Unit{}
    case Dm.Scope.def{} _:
      Unit{}
    case Dm.Scope.file{} _:
      Unit{}
    case Dm.Scope.cone{} _:
      Unit{}
    case Dm.Scope.all{} False{}:
      %Equal.sym(L.Res, L.Fresh(files, roots), r, er) : {Sp.Spec.native(_) == True{} : Bool}
      native_of(r, now, n)

def asked_ok(a: L.Asked, meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +roots: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +sc: Dm.Scope, +open: List<&2, X.Bytes>, +fuel: U32, +files: L.Files,
  +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta), +asks: Asks(sc, is_synth, files, roots, open),
  +er: {L.Asked.r(a) == L.Fresh(files, roots) : L.Res}, kg: KG(L.Asked.k(a)), ef: {L.Kept.f(L.Asked.k(a)) == files : L.Files})
  -> Post(sc, is_synth, target, files, Dm.Check.after_ask(a, meta, sk_opt, roots, target, is_synth, sc, open, fuel)):
  match a meta:
    case L.Asked{+kp1, +r} Dm.Meta{+k, _, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (_, (_, fg)) = core
      +stub = Bool.pick(Maybe<&2, X.Bytes>, is_synth, Some{target}, None{})
      +eb = Equal.cong(L.Res, Dm.Emitted, z => Dm.Load.emit(z, False{}, Bool.not(is_synth), stub), L.Fresh(files, roots), r, Equal.sym(L.Res, r, L.Fresh(files, roots), er))
      refused_or(Dm.Foreign.of(r, sc, L.Kept.f(kp1)), Dm.Meta{k, kp1, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt,
        m => s => Dm.Check.with_emitted(Dm.Load.emit(r, False{}, Bool.not(is_synth), stub), m, s, roots, target, is_synth, sc, open, fuel), sc, is_synth, target, files,
        Tuple{kg, Tuple{ef, fg}}, hsk,
        m => s => c => h => n => emitted_ok(Dm.Load.emit(r, False{}, Bool.not(is_synth), stub), m, s, roots, target, is_synth, sc, open, fuel, files, c, h, asks,
          native_got(sc, is_synth, files, roots, open, asks, r, L.Kept.f(kp1), Equal.sym(L.Res, r, L.Fresh(files, roots), er), n), eb))

def front_ok(+kp: L.Kept, meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +roots: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +sc: Dm.Scope, +open: List<&2, X.Bytes>, +fuel: U32, +files: L.Files,
  +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta), asks: Asks(sc, is_synth, files, roots, open), p: Asked.Good(L.Front.ask(kp, roots), L.Kept.f(kp), roots), +ef: {L.Kept.f(kp) == files : L.Files})
  -> Post(sc, is_synth, target, files, Dm.Check.after_ask(L.Front.ask(kp, roots), meta, sk_opt, roots, target, is_synth, sc, open, fuel)):
  (er, kg1) = p
  asked_ok(L.Front.ask(kp, roots), meta, sk_opt, roots, target, is_synth, sc, open, fuel, files, core, hsk, asks,
    Equal.trans(L.Res, L.Asked.r(L.Front.ask(kp, roots)), L.Fresh(L.Kept.f(kp), roots), L.Fresh(files, roots), er, Equal.cong(L.Files, L.Res, z => L.Fresh(z, roots), L.Kept.f(kp), files, ef)),
    kg1,
    Equal.trans(L.Files, L.Kept.f(L.Asked.k(L.Front.ask(kp, roots))), L.Kept.f(kp), files, ask_preserves_f(kp, roots), ef))

def cone_kept(+files: L.Files, +rs: List<&2, X.Bytes>, +target: X.Bytes, +sd: List<&2, Bk.Def>, +st: Nm.Trie<Bk.Def>, +so: List<&2, X.Bytes>,
  +eb: {Emit.book(files, rs) == Dm.Emitted.ok{sd} : Dm.Emitted}, +es: {st == Dm.Defs.trie(sd, Nm.Trie.empty{}) : Nm.Trie<Bk.Def>}, +eo: {so == Nil{} : List<&2, X.Bytes>})
  -> Cone.Facts(files, Dm.Cone.names(Dm.Kernel.name(target, st), sd, st), sd, so, Dm.Kernel.name(target, Dm.Defs.trie(sd, Nm.Trie.empty{}))):
  %Equal.sym(Nm.Trie<Bk.Def>, st, Dm.Defs.trie(sd, Nm.Trie.empty{}), es) : Cone.Facts(files, Dm.Cone.names(Dm.Kernel.name(target, _), sd, _), sd, so, Dm.Kernel.name(target, Dm.Defs.trie(sd, Nm.Trie.empty{})))
  Tuple{eo, Tuple{rs, Tuple{eb, cone_holds(Dm.Kernel.name(target, Dm.Defs.trie(sd, Nm.Trie.empty{})), sd, Dm.Defs.trie(sd, Nm.Trie.empty{}))}}}

# a kept book that serves a check gives the facts of its claim
def serves_all(sr: Dm.From, sc: Dm.Scope, +target: X.Bytes, +roots: List<&2, X.Bytes>, +files: L.Files, +sd: List<&2, Bk.Def>, +st: Nm.Trie<Bk.Def>, +so: List<&2, X.Bytes>,
  is_synth: Bool, fg: From.Good(sr, files, sd, st, so), e: {True{} == Dm.From.serves(sr, sc, target, roots, st) : Bool})
  -> Facts(sc, is_synth, target, files, Dm.Check.names(sc, roots, sd, st, target), sd, so):
  match sr sc is_synth:
    case Dm.From.all{} Dm.Scope.all{} False{}:
      (+nat, (+eb, (+es, +eo))) = fg
      Tuple{{==}, Tuple{eb, Tuple{nat, eo}}}
    case Dm.From.stale{} Dm.Scope.all{} False{}:
      false_eq_true(Facts(Dm.Scope.all{}, False{}, target, files, Some{Sl.Defs.names(sd)}, sd, so), Equal.sym(Bool, True{}, False{}, e))
    case Dm.From.roots{} Dm.Scope.all{} False{}:
      false_eq_true(Facts(Dm.Scope.all{}, False{}, target, files, Some{Sl.Defs.names(sd)}, sd, so), Equal.sym(Bool, True{}, False{}, e))
    case Dm.From.stale{} Dm.Scope.cone{} False{}:
      false_eq_true(Facts(Dm.Scope.cone{}, False{}, target, files, Dm.Check.names(Dm.Scope.cone{}, roots, sd, st, target), sd, so), Equal.sym(Bool, True{}, False{}, e))
    case Dm.From.roots{} Dm.Scope.cone{} False{}:
      (+rs, (+eb, (+es, +eo))) = fg
      cone_kept(files, rs, target, sd, st, so, eb, es, eo)
    case Dm.From.all{} Dm.Scope.cone{} False{}:
      (_, (+eb, (+es, +eo))) = fg
      cone_kept(files, Sp.Spec.roots(files), target, sd, st, so, eb, es, eo)
    case _ Dm.Scope.all{} True{}:
      Unit{}
    case _ Dm.Scope.def{} _:
      Unit{}
    case _ Dm.Scope.file{} _:
      Unit{}
    case _ Dm.Scope.cone{} True{}:
      Unit{}


def Serving(sc: Dm.Scope, +target: X.Bytes, +roots: List<&2, X.Bytes>, meta: Dm.Meta) -> Bool:
  match meta:
    case Dm.Meta{_, _, _, +st, _, sr, _, _, _, _, _, _, _, _}:
      Dm.From.serves(sr, sc, target, roots, st)

# a check is fast only when the kept book serves it
def Fast(fast: Bool, sc: Dm.Scope, +target: X.Bytes, +roots: List<&2, X.Bytes>, meta: Dm.Meta) -> Data:
  match fast:
    case True{}:
      {True{} == Serving(sc, target, roots, meta) : Bool}
    case False{}:
      Unit

def fast_of(fast: Bool, sc: Dm.Scope, +target: X.Bytes, +roots: List<&2, X.Bytes>, meta: Dm.Meta, e: {fast == Serving(sc, target, roots, meta) : Bool}) -> Fast(fast, sc, target, roots, meta):
  match fast:
    case True{}:
      e
    case False{}:
      Unit{}

def dispatch_ok(fast: Bool, meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +roots: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +sc: Dm.Scope, +open: List<&2, X.Bytes>, +fuel: U32, +files: L.Files,
  +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta), asks: Asks(sc, is_synth, files, roots, open), ef: Fast(fast, sc, target, roots, meta))
  -> Post(sc, is_synth, target, files, Dm.Check.dispatch(fast, meta, sk_opt, roots, target, is_synth, sc, open, fuel)):
  match fast meta sk_opt:
    case True{} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, sh, +cs, +cn, +en, +ed, +et, +el, +rev} Some{sk}:
      (+kg, (+efl, +fg)) = core
      ask_ok(Dm.Check.names(sc, roots, sd, st, target), sk, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, target, is_synth, fuel, sc, files,
        Tuple{kg, Tuple{efl, fg}}, serves_all(sr, sc, target, roots, files, sd, st, so, is_synth, fg, ef), hsk)
    case True{} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev} None{}:
      (+kg, (+efl, +fg)) = core
      front_ok(kp, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, None{}, roots, target, is_synth, sc, open, fuel, files,
        Tuple{kg, Tuple{efl, fg}}, hsk, asks, ask_kg(kp, roots, kg), efl)
    case False{} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev} sk0:
      (+kg, (+efl, +fg)) = core
      front_ok(kp, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk0, roots, target, is_synth, sc, open, fuel, files,
        Tuple{kg, Tuple{efl, fg}}, hsk, asks, ask_kg(kp, roots, kg), efl)

def Rooted(sc: Dm.Scope, +roots: List<&2, X.Bytes>, +files: L.Files) -> Data:
  match sc:
    case Dm.Scope.all{}:
      Roots(roots, files)
    case _:
      Unit

def asks_of(sc: Dm.Scope, +files: L.Files, +k: X.Bytes, +rest: List<&2, X.Bytes>, h: Rooted(sc, Con{k, rest}, files)) -> Asks(sc, False{}, files, Con{k, rest}, Nil{}):
  match sc:
    case Dm.Scope.all{}:
      Tuple{h, {==}}
    case Dm.Scope.def{}:
      {==}
    case Dm.Scope.file{}:
      {==}
    case Dm.Scope.cone{}:
      {==}

def resolved_ok(roots: List<&2, X.Bytes>, meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +sc: Dm.Scope, +target: X.Bytes, +fuel: U32, +files: L.Files,
  +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta), rooted: Rooted(sc, roots, files))
  -> Post(sc, False{}, target, files, Dm.Check.resolved(roots, meta, sk_opt, sc, target, fuel)):
  match roots meta:
    case Nil{} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{Tuple{core, hsk}, claim_err(sc, False{}, target, files, Dm.Scope.missing_msg(sc, target))}
    case Con{+n0, +ns} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +all : List<&2, X.Bytes> = Con{n0, ns}
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +fast = Dm.From.serves(sr, sc, target, all, st)
      dispatch_ok(fast, meta, sk_opt, all, target, False{}, sc, Nil{}, fuel, files, core, hsk, asks_of(sc, files, n0, ns, rooted), fast_of(fast, sc, target, all, meta, {==}))

def rooted_of(sc: Dm.Scope, +kp: L.Kept, +target: X.Bytes, +files: L.Files, +kg: KG(kp), +ef: {L.Kept.f(kp) == files : L.Files}) -> Rooted(sc, Dm.Scope.resolve(sc, target, kp), files):
  match sc:
    case Dm.Scope.all{}:
      (%ef : Roots(Dm.Scope.resolve(Dm.Scope.all{}, target, kp), _); resolve_all(kp, target, kg))
    case Dm.Scope.def{}:
      Unit{}
    case Dm.Scope.file{}:
      Unit{}
    case Dm.Scope.cone{}:
      Unit{}

def check_ok(meta: Dm.Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +sc: Dm.Scope, +target: X.Bytes, +fuel: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk_opt, meta))
  -> Post(sc, False{}, target, files, Dm.Handle.check(meta, sk_opt, sc, target, fuel)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (+kg, (+ef, +fg)) = core
      resolved_ok(Dm.Scope.resolve(sc, target, kp), Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, sc, target, fuel, files,
        Tuple{kg, Tuple{ef, fg}}, hsk, rooted_of(sc, kp, target, files, kg, ef))

# A later page of a check keeps the session serving
# -------------------------------------------------

def Kept.on(-R: Pg.Solved(B.Kept) -> Type, +i: D.Instance, +batch: List<&2, D.Question>) -> Type:
  @page: V.Page -> @sess: F.Session<B.Kept> -> @left: U32 -> @done: Bool -> Serves(sess, i, batch) -> R(Contract.Solved{page, sess, left, done})

def later_rest(rest: List<&2, D.Question>, +c: V.Compiled, held: Pg.Held(B.Kept), +batch: List<&2, D.Question>, +next: Nat, +again: Bool, +page: V.Page, +fuel: U32, st: V.Stay, +i: D.Instance, +r: Ssp.Represents(c, i), hs: Ssp.Stay.Part<st, i>,
  er: {rest == D.Questions.drop(next, batch) : List<&2, D.Question>}, -R: Pg.Solved(B.Kept) -> Type, k: Kept.on(R, i, batch))
  -> R(F.Solved.held(B.Kept, V.Session.of(rest, c, batch, next, again, page, fuel), held, st)):
  match rest:
    case Nil{}:
      k(page, F.Session{V.Session{c, batch, batch, 0n, True{}}, held, st}, fuel, True{},
        Tuple{Ssp.Serves.Of{r, {==}, Equal.sym(List<&2, D.Question>, D.Questions.drop(0n, batch), batch, Pg.drop_zero(batch))}, hs})
    case Con{+q, +more}:
      k(page, F.Session{V.Session{c, batch, Con{q, more}, next, again}, held, st}, fuel, again,
        Tuple{Ssp.Serves.Of{r, {==}, er}, hs})

def later_paid(z: V.Paid & V.Stay, -held: Pg.Held(B.Kept), +i: D.Instance, +batch: List<&2, D.Question>, +c: V.Compiled, +next: Nat, +again: Bool, +fuel: U32, +a: U32, +w: U32, +x: U32, +y: U32,
  hw: Rw.Ran.Ok(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, c, fuel, held, batch, again, z),
  -R: Pg.Solved(B.Kept) -> Type, k: Kept.on(R, i, batch))
  -> R(F.Solver.page.paid(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, z, held, U32.to_nat(a), Bool.not(U32.is_zero(w)), batch, D.Questions.drop(next, batch), next, again)):
  match z hw:
    case Tuple{V.Paid{+c1, +f1}, st} Tuple{wk, hs}:
      +l : Contract.Limits = Contract.Limits{a, w, x, y}
      +m = U32.to_nat(a)
      +rows = D.Questions.drop(next, batch)
      wk(u => R(Pg.After(B.Kept, u, batch, rows, next, again, l, st)),
        +c2 => held2 => +fuel2 => more => went => Pg.after(B.Kept, c2, held2, fuel2, more, batch, rows, next, again, l, st, R,
          later_rest(D.Questions.drop(m, rows), Pg.Seen(c2, rows, l), held2, batch, Nat.add(next, m), again, Pg.The(Pg.Seen(c2, rows, l), rows, next, l), fuel2, st, i,
            page_seen(i, c, fuel, Pg.Seen(c2, rows, l), fuel2, Wt.look(i, c, fuel, l, rows, c2, fuel2, went)), hs, Me.drop_add(next, m, batch), R, k)))

def later_ok(sess: F.Session<B.Kept>, +i: D.Instance, +batch: List<&2, D.Question>, h: Serves(sess, i, batch), +fuel: U32, +a: U32, +w: U32, +x: U32, +y: U32,
  -R: Pg.Solved(B.Kept) -> Type, k: Kept.on(R, i, batch))
  -> R(Dm.Check.page(sess, fuel, Contract.Limits{a, w, x, y})):
  match sess h:
    case F.Session{V.Session{+c, +asked, +left, +next, +again}, held, st} Tuple{Ssp.Serves.Of{+r, +eb, +el}, hs}:
      %Equal.sym(List<&2, D.Question>, left, D.Questions.drop(next, asked), el) : R(Dm.Check.page(F.Session{V.Session{c, asked, _, next, again}, held, st}, fuel, Contract.Limits{a, w, x, y}))
      %Equal.sym(List<&2, D.Question>, asked, batch, eb) : R(Dm.Check.page(F.Session{V.Session{c, _, D.Questions.drop(next, _), next, again}, held, st}, fuel, Contract.Limits{a, w, x, y}))
      Wt.went(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, c, fuel, batch, held, again, st, r, hs,
        z => R(F.Solver.page.paid(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, z, held, U32.to_nat(a), Bool.not(U32.is_zero(w)), batch, D.Questions.drop(next, batch), next, again)),
        z => hw => later_paid(z, held, i, batch, c, next, again, fuel, a, w, x, y, hw, R, k))

# The other commands
# ------------------

def Inv.turn(+files: L.Files, t: Dm.Turn) -> Type:
  Inv(files, Sp.Spec.next(t))

def keep(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, cur: Dm.Cursor, +files: L.Files, +core: Core(files, meta), hsk: Sk(cur, sk, meta)) -> Inv(files, Dm.Demand{meta, sk, cur}):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}

def reclaimed(cur: Dm.Cursor, sk: Maybe<&1, F.Kept<B.Kept>>, meta: Dm.Meta, h: Sk(cur, sk, meta),
  -R: Maybe<&1, F.Kept<B.Kept>> -> Type, k: @s: Maybe<&1, F.Kept<B.Kept>> -> Sk(Dm.Cursor.none{}, s, meta) -> R(s)) -> R(Dm.Cursor.reclaim(cur, sk)):
  match meta:
    case Dm.Meta{_, _, +sd, _, +so, _, _, _, _, _, _, _, _, _}:
      with_reclaimed(cur, sk, sd, so, h, R, k)

def kg_no_host(k: L.Kept) -> KG(Dm.Kept.no_host(k)):
  match k:
    case L.Kept{_, _, _}:
      Unit{}

def hostless_is(f: L.Files) -> {Dm.Files.no_host(f) == Sp.Spec.hostless(f) : L.Files}:
  match f:
    case L.Files{_, _, _}:
      {==}

def edit_spec(b: Bool, +files: L.Files, +path: X.Bytes, +bs: X.Bytes)
  -> {L.Kept.f(Bool.pick(Unit -> L.Kept, b, u => L.Kept{files, None{}, None{}}, u => L.Kept.edit(L.Kept{files, None{}, None{}}, path, bs))(Unit{})) == Sp.Spec.edited(b, files, path, bs) : L.Files}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def load_kept(meta: Dm.Meta, +bundle: X.Bytes) -> Inv.turn(Dm.Files.no_host(L.Files.indexed(bundle)), Dm.Handle.load(meta, bundle)):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{Tuple{kg_no_host(L.Kept.first(bundle)), Tuple{{==}, Unit{}}}, Unit{}}

def load_ok(+meta: Dm.Meta, +bundle: X.Bytes) -> Inv.turn(Sp.Spec.hostless(L.Files.indexed(bundle)), Dm.Handle.load(meta, bundle)):
  %hostless_is(L.Files.indexed(bundle)) : Inv.turn(_, Dm.Handle.load(meta, bundle))
  load_kept(meta, bundle)

def edit_kept(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +path: X.Bytes, +bs: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(L.Kept.f(Dm.Kept.edit_plain(L.Kept{files, None{}, None{}}, path, bs)), Dm.Handle.edit(meta, sk, path, bs)):
  match meta:
    case Dm.Meta{_, +kp, +sd, +st, +so, _, _, _, _, _, _, _, _, _}:
      (+kg, (+ef, _)) = core
      +host = Dm.Path.in_list(path, L.Path.hosts())
      Tuple{Tuple{kg_plain(host, kp, path, bs, kg), Tuple{plain_f(host, kp, files, path, bs, ef), Unit{}}}, hsk}

def edit_ok(+meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +path: X.Bytes, +bs: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(Sp.Spec.edited(Dm.Path.in_list(path, L.Path.hosts()), files, path, bs), Dm.Handle.edit(meta, sk, path, bs)):
  %edit_spec(Dm.Path.in_list(path, L.Path.hosts()), files, path, bs) : Inv.turn(_, Dm.Handle.edit(meta, sk, path, bs))
  edit_kept(meta, sk, path, bs, files, core, hsk)

# The compile path
# ----------------

def compiled_ok(c: En.Compiled, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Compile.compiled(c, meta, sk)):
  match c meta:
    case En.Compiled{_, +st1, _} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}

def gated_ok(left: Ga.Names(), +part: List<&2, Bk.Def>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Compile.gated(left, part, meta, sk)):
  match left meta:
    case Con{k, _} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}
    case Nil{} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +old_ds, +old_t, +loaded, +rev}:
      +new_t = Dm.Defs.trie(part, Nm.Trie.empty{})
      +m1 : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, part, new_t, True{}, rev}
      compiled_ok(Dm.Engine.compile_sync(loaded, old_ds, old_t, part, new_t, en), m1, sk, files, core, hsk)

def built_ok(em: Dm.Emitted, +is_main: Bool, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Compile.emitted(em, is_main, meta, sk)):
  match em:
    case Dm.Emitted.err{_}:
      keep(meta, sk, Dm.Cursor.none{}, files, core, hsk)
    case Dm.Emitted.ok{+ds}:
      +part = Bool.pick(List<&2, Bk.Def>, is_main, Gp.Book.part(ds), ds)
      gated_ok(Ga.Book.left(part), part, meta, sk, files, core, hsk)

def compile_asked_ok(a: L.Asked, +is_main: Bool, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Compile.asked(a, is_main, meta, sk)):
  match a meta:
    case L.Asked{+k1, +r} Dm.Meta{_, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      built_ok(Dm.Load.emit(r, True{}, True{}, None{}), is_main, Dm.Meta{k1, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, files, core, hsk)

def compile_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +entry: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.compile(meta, sk, entry)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      compile_asked_ok(L.Front.ask(k, [entry]), Sd.Name.is_eq(entry, X.Bytes.of("main")), Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, files, core, hsk)

# The graph commands
# ------------------

def memo_meta(meta: Dm.Meta, +m1: R.Memo) -> Dm.Meta:
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      Dm.Meta{k, G.Memo.with(kp, m1), sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def memo_keep(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +m1: R.Memo, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, m1))
  -> Inv(files, Dm.Demand{memo_meta(meta, m1), sk, Dm.Cursor.none{}}):
  match meta:
    case Dm.Meta{_, +kp, +sd, +st, +so, +sr, _, _, _, _, _, _, _, _}:
      (+kg, (+ef, fg)) = core
      +info1 : Info(L.Kept.f(kp), m1) = (%Equal.sym(L.Files, L.Kept.f(kp), files, ef) : Info(_, m1); info)
      Tuple{Tuple{kg_with(kp, m1, info1, kg), Tuple{Equal.trans(L.Files, L.Kept.f(G.Memo.with(kp, m1)), L.Kept.f(kp), files, with_f(kp, m1), ef), fg}}, hsk}

def ensured_of(meta: Dm.Meta, +files: L.Files, +core: Core(files, meta)) -> Ensured(G.Memo.ensure(Dm.Meta.kept_plain(meta)), files):
  match meta:
    case Dm.Meta{_, +kp, _, _, _, _, _, _, _, _, _, _, _, _}:
      (+kg, (+ef, _)) = core
      (%ef : Ensured(G.Memo.ensure(kp), _); ensured(kp, kg))

def texts_of(meta: Dm.Meta, +files: L.Files, +core: Core(files, meta)) -> {L.Files.all(L.Kept.f(Dm.Meta.kept_plain(meta))) == L.Files.all(files) : Nm.Trie<X.Pack>}:
  match meta:
    case Dm.Meta{_, +kp, _, _, _, _, _, _, _, _, _, _, _, _}:
      (_, (+ef, _)) = core
      Equal.cong(L.Files, Nm.Trie<X.Pack>, z => L.Files.all(z), L.Kept.f(kp), files, ef)

def holes_res_ok(hr: G.HolesRes, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, holes_m(hr)))
  -> Inv.turn(files, Dm.Handle.holes.res(hr, meta, sk)):
  match hr meta:
    case G.HolesRes{+m1, +hs} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      memo_keep(Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, m1, files, core, hsk, info)

def holes_memo_ok(mm: Maybe<&2, R.Memo>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +entry: Maybe<&2, X.Bytes>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Ensured(mm, files))
  -> Inv.turn(files, Dm.Handle.holes.memo(mm, meta, sk, entry)):
  match mm meta:
    case None{} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}
    case Some{+m} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +all = L.Files.all(L.Kept.f(kp))
      holes_res_ok(G.Reach.holes(m, all, entry), meta, sk, files, core, hsk,
        (%Equal.sym(Nm.Trie<X.Pack>, all, L.Files.all(files), texts_of(meta, files, core)) : Info(files, holes_m(G.Reach.holes(m, _, entry)))
         info_holes(entry, files, m, info)))

def holes_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +entry: Maybe<&2, X.Bytes>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.holes(meta, sk, entry)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      holes_memo_ok(G.Memo.ensure(kp), meta, sk, entry, files, core, hsk, ensured_of(meta, files, core))

def cost_reply_ok(cdefs: U32, cbytes: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.cost.reply(cdefs, cbytes, meta, sk, target, top_k)):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}

def cost_memo_reply(+cdefs: U32, +cbytes: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +m1: R.Memo, +target: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, m1))
  -> Inv.turn(files, Dm.Handle.cost.reply(cdefs, cbytes, Dm.Meta.with_kept_plain(meta, G.Memo.with(Dm.Meta.kept_plain(meta), m1)), sk, target, top_k)):
  match meta:
    case Dm.Meta{_, +kp, +sd, +st, +so, +sr, _, _, _, _, _, _, _, _}:
      (+kg, (+ef, fg)) = core
      +info1 : Info(L.Kept.f(kp), m1) = (%Equal.sym(L.Files, L.Kept.f(kp), files, ef) : Info(_, m1); info)
      Tuple{Tuple{kg_with(kp, m1, info1, kg), Tuple{Equal.trans(L.Files, L.Kept.f(G.Memo.with(kp, m1)), L.Kept.f(kp), files, with_f(kp, m1), ef), fg}}, hsk}

def cost_cone_ok(cr: G.ConeRes, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, cone_m(cr)))
  -> Inv.turn(files, Dm.Handle.cost.cone(cr, meta, sk, target, top_k)):
  match cr meta:
    case G.ConeRes{+m1, G.Cone{+cdefs, +cbytes, _}} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      cost_memo_reply(cdefs, cbytes, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, m1, target, top_k, files, core, hsk, info)

def cost_some_ok(+m: R.Memo, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, m))
  -> Inv.turn(files, Dm.Handle.cost.cone(G.Reach.cone(m, L.Files.all(L.Kept.f(Dm.Meta.kept_plain(meta))), target), meta, sk, target, top_k)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +all = L.Files.all(L.Kept.f(kp))
      cost_cone_ok(G.Reach.cone(m, all, target), meta, sk, target, top_k, files, core, hsk,
        (%Equal.sym(Nm.Trie<X.Pack>, all, L.Files.all(files), texts_of(meta, files, core)) : Info(files, cone_m(G.Reach.cone(m, _, target)))
         info_reach_cone(files, m, target, info)))

def cost_memo_ok(mm: Maybe<&2, R.Memo>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Ensured(mm, files))
  -> Inv.turn(files, Dm.Handle.cost.memo(mm, meta, sk, target, top_k)):
  match mm target:
    case None{} _:
      cost_reply_ok(0, 0, meta, sk, target, top_k, files, core, hsk)
    case Some{_} Nil{}:
      cost_reply_ok(0, 0, meta, sk, target, top_k, files, core, hsk)
    case Some{+m} Con{+b, +rest}:
      cost_some_ok(m, meta, sk, Con{b, rest}, top_k, files, core, hsk, info)

def cost_cmd_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.cost(meta, sk, target, top_k)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      cost_memo_ok(G.Memo.ensure(kp), meta, sk, target, top_k, files, core, hsk, ensured_of(meta, files, core))

def hubs_res_ok(hr: G.HubsRes, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, hubs_m(hr)))
  -> Inv.turn(files, Dm.Handle.hubs.res(hr, meta, sk)):
  match hr meta:
    case G.HubsRes{+m1, +hs} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      memo_keep(Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, m1, files, core, hsk, info)

def hubs_memo_ok(mm: Maybe<&2, R.Memo>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +entry: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Ensured(mm, files))
  -> Inv.turn(files, Dm.Handle.hubs.memo(mm, meta, sk, entry, top_k)):
  match mm meta:
    case None{} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}
    case Some{+m} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +all = L.Files.all(L.Kept.f(kp))
      +top = Bool.pick(U32, U32.is_zero(top_k), 20, top_k)
      hubs_res_ok(G.Reach.hubs(m, all, entry, top), meta, sk, files, core, hsk,
        (%Equal.sym(Nm.Trie<X.Pack>, all, L.Files.all(files), texts_of(meta, files, core)) : Info(files, hubs_m(G.Reach.hubs(m, _, entry, top)))
         info_hubs(G.Memo.ids(m, entry), files, m, top, info)))

def hubs_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +entry: X.Bytes, +top_k: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.hubs(meta, sk, entry, top_k)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      hubs_memo_ok(G.Memo.ensure(kp), meta, sk, entry, top_k, files, core, hsk, ensured_of(meta, files, core))

def why_reply_ok(path: Maybe<&2, List<&2, X.Bytes>>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +name: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.why.reply(path, meta, sk, name)):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}

def why_memo_reply(+path: Maybe<&2, List<&2, X.Bytes>>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +m1: R.Memo, +name: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, m1))
  -> Inv.turn(files, Dm.Handle.why.reply(path, Dm.Meta.with_kept_plain(meta, G.Memo.with(Dm.Meta.kept_plain(meta), m1)), sk, name)):
  match meta:
    case Dm.Meta{_, +kp, +sd, +st, +so, +sr, _, _, _, _, _, _, _, _}:
      (+kg, (+ef, fg)) = core
      +info1 : Info(L.Kept.f(kp), m1) = (%Equal.sym(L.Files, L.Kept.f(kp), files, ef) : Info(_, m1); info)
      Tuple{Tuple{kg_with(kp, m1, info1, kg), Tuple{Equal.trans(L.Files, L.Kept.f(G.Memo.with(kp, m1)), L.Kept.f(kp), files, with_f(kp, m1), ef), fg}}, hsk}

def why_res_ok(pr: G.PathRes, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +name: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Info(files, path_m(pr)))
  -> Inv.turn(files, Dm.Handle.why.res(pr, meta, sk, name)):
  match pr meta:
    case G.PathRes{+m1, +path} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      why_memo_reply(path, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, m1, name, files, core, hsk, info)

def why_memo_ok(mm: Maybe<&2, R.Memo>, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +name: X.Bytes, +entry: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta), info: Ensured(mm, files))
  -> Inv.turn(files, Dm.Handle.why.memo(mm, meta, sk, name, entry)):
  match mm meta:
    case None{} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      why_reply_ok(None{}, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, name, files, core, hsk)
    case Some{+m} Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +all = L.Files.all(L.Kept.f(kp))
      why_res_ok(G.Reach.path(m, all, entry, name), meta, sk, name, files, core, hsk,
        (%Equal.sym(Nm.Trie<X.Pack>, all, L.Files.all(files), texts_of(meta, files, core)) : Info(files, path_m(G.Reach.path(m, _, entry, name)))
         info_path(files, m, entry, name, info)))

def why_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +name: X.Bytes, +entry: X.Bytes, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.why(meta, sk, name, entry)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      why_memo_ok(G.Memo.ensure(kp), meta, sk, name, entry, files, core, hsk, ensured_of(meta, files, core))

# Suggest, status, next
# ---------------------

def step_done_ok(done: Bool, +text: X.Bytes, s1: Sg.Search, +fuel: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Suggest.step.done(done, text, s1, fuel, meta, sk)):
  match done meta:
    case True{} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}
    case False{} Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}

def suggest_step_ok(s: Sg.Search, +fuel: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Suggest.step(s, fuel, meta, sk)):
  +s1 = Sg.Search.resume(U32.to_nat(Bool.pick(U32, U32.is_zero(fuel), 16, fuel)), s)
  step_done_ok(Dm.Suggest.is_done(s1), Sg.Offers.put(Sg.Search.results(s1)), s1, fuel, meta, sk, files, core, hsk)

def suggest_emitted_ok(em: Dm.Emitted, +root: X.Bytes, +fuel: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Suggest.emitted(em, root, fuel, meta, sk)):
  match em:
    case Dm.Emitted.err{_}:
      keep(meta, sk, Dm.Cursor.none{}, files, core, hsk)
    case Dm.Emitted.ok{+ds}:
      +kroot = Dm.Kernel.name(root, Dm.Defs.trie(ds, Nm.Trie.empty{}))
      suggest_step_ok(Sg.Search.start(ds, Fx.Defs.of(ds), kroot), fuel, meta, sk, files, core, hsk)

def suggest_asked_ok(a: L.Asked, +root: X.Bytes, +fuel: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta),
  kg: KG(L.Asked.k(a)), ef: {L.Kept.f(L.Asked.k(a)) == files : L.Files})
  -> Inv.turn(files, Dm.Suggest.asked(a, root, fuel, meta, sk)):
  match a meta:
    case L.Asked{+kp1, +r} Dm.Meta{+k, _, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (_, (_, fg)) = core
      suggest_emitted_ok(Dm.Load.emit(r, False{}, True{}, None{}), root, fuel, Dm.Meta{k, kp1, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, files,
        Tuple{kg, Tuple{ef, fg}}, hsk)

def suggest_front_ok(+kp: L.Kept, +root: X.Bytes, +fuel: U32, meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta),
  p: Asked.Good(L.Front.ask(kp, [root]), L.Kept.f(kp), [root]), +ef: {L.Kept.f(kp) == files : L.Files})
  -> Inv.turn(files, Dm.Suggest.asked(L.Front.ask(kp, [root]), root, fuel, meta, sk)):
  (_, kg1) = p
  suggest_asked_ok(L.Front.ask(kp, [root]), root, fuel, meta, sk, files, core, hsk, kg1,
    Equal.trans(L.Files, L.Kept.f(L.Asked.k(L.Front.ask(kp, [root]))), L.Kept.f(kp), files, ask_preserves_f(kp, [root]), ef))

def suggest_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +root: X.Bytes, +fuel: U32, +files: L.Files, +core: Core(files, meta), hsk: Sk(Dm.Cursor.none{}, sk, meta))
  -> Inv.turn(files, Dm.Handle.suggest(meta, sk, root, fuel)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      (+kg, (+ef, +fg)) = core
      suggest_front_ok(kp, root, fuel, Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, files, Tuple{kg, Tuple{ef, fg}}, hsk, ask_kg(kp, [root], kg), ef)

def status_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, cur: Dm.Cursor, +files: L.Files, +core: Core(files, meta), hsk: Sk(cur, sk, meta))
  -> Inv.turn(files, Dm.Handle.status(meta, sk, cur)):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{core, hsk}

def post_inv(+sc: Dm.Scope, +is_synth: Bool, +target: X.Bytes, +files: L.Files, -t: Dm.Turn, p: Post(sc, is_synth, target, files, t)) -> Inv.turn(files, t):
  (inv, _) = p
  inv

def next_page_ok(sess: F.Session<B.Kept>, meta: Dm.Meta, +names: List<&2, X.Bytes>, +target: X.Bytes, +is_synth: Bool, +fuel: U32, +files: L.Files, +batch: List<&2, D.Question>,
  +core: Core(files, meta), serves: Serves.of(sess, meta, batch))
  -> Inv.turn(files, Dm.Check.finish(Dm.Check.page(sess, fuel, Contract.Limits{U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1), Bool.pick(U32, is_synth, 1, 0), 0, 0}), meta, names, target, is_synth, fuel)):
  match meta:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev}:
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      +i : D.Instance = D.Instance{sd, so}
      +a = U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1)
      +w = Bool.pick(U32, is_synth, 1, 0)
      later_ok(sess, i, batch, serves, fuel, a, w, 0, 0,
        s => Inv.turn(files, Dm.Check.finish(s, meta, names, target, is_synth, fuel)),
        page => sess2 => left => done => serves2 => post_inv(Dm.Scope.def{}, is_synth, target, files, Dm.Check.finish(Contract.Solved{page, sess2, left, done}, meta, names, target, is_synth, fuel),
          finish_ok(page, sess2, left, done, meta, names, target, is_synth, fuel, Dm.Scope.def{}, files, batch, 0n, False{}, core, serves2, Unit{})))

def next_ok(meta: Dm.Meta, sk: Maybe<&1, F.Kept<B.Kept>>, cur: Dm.Cursor, +fuel_opt: Maybe<&2, U32>, +files: L.Files, +core: Core(files, meta), hsk: Sk(cur, sk, meta))
  -> Inv.turn(files, Dm.Handle.next(meta, sk, cur, fuel_opt)):
  match meta cur:
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev} Dm.Cursor.none{}:
      Tuple{core, hsk}
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev} Dm.Cursor.check{sess, +names, +target, +is_synth, +saved}:
      (batch, serves) = hsk
      +meta : Dm.Meta = Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}
      next_page_ok(sess, meta, names, target, is_synth, Maybe.default(&2, U32, fuel_opt, saved), files, batch, core, serves)
    case Dm.Meta{+k, +kp, +sd, +st, +so, +sr, +sh, +cs, +cn, +en, +ed, +et, +el, +rev} Dm.Cursor.suggest{search, +saved}:
      suggest_step_ok(search, Maybe.default(&2, U32, fuel_opt, saved), Dm.Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk, files, core, hsk)

# Each command keeps what holds of a reached state
# ------------------------------------------------

def Claim.cmd(c: Dm.Cmd, +files: L.Files, +said: X.Bytes) -> Type:
  match c:
    case Dm.Cmd.check{sc, target, _}:
      Claim(sc, False{}, target, files, said)
    case _:
      Unit

def Step(+files: L.Files, +c: Dm.Cmd, d: Dm.Demand) -> Type:
  Sigma<Inv(Sp.Spec.files.step(files, c), Sp.Spec.next(Dm.Server.step(d, c))), _ => Claim.cmd(c, files, Sp.Spec.said(Dm.Server.step(d, c)))>

def sk_none(meta: Dm.Meta) -> Sk(Dm.Cursor.none{}, None{}, meta):
  match meta:
    case Dm.Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def step_ok(d: Dm.Demand, +c: Dm.Cmd, +files: L.Files, inv: Inv(files, d)) -> Step(files, c, d):
  match d c:
    case Dm.Demand{+meta, _, _} Dm.Cmd.load{+bundle}:
      Tuple{load_ok(meta, bundle), Unit{}}
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.edit{+path, +bs}:
      (+core, hsk) = inv
      +after = Sp.Spec.files.step(files, Dm.Cmd.edit{path, bs})
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(after, Dm.Handle.edit(meta, s, path, bs)), _ => Unit>,
        s => h => Tuple{edit_ok(meta, s, path, bs, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.check{+sc, +target, +fuel}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Post(sc, False{}, target, files, Dm.Handle.check(meta, s, sc, target, fuel)),
        s => h => check_ok(meta, s, sc, target, fuel, files, core, h))
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.synth{+target, +fuel}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.synth(meta, s, target, fuel)), _ => Unit>,
        s => h => Tuple{post_inv(Dm.Scope.def{}, True{}, target, files, Dm.Handle.synth(meta, s, target, fuel),
          dispatch_ok(False{}, meta, s, [target], target, True{}, Dm.Scope.def{}, [target], fuel, files, core, h, Unit{}, Unit{})), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.compile{+entry, _}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.compile(meta, s, entry)), _ => Unit>,
        s => h => Tuple{compile_ok(meta, s, entry, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.holes{+entry}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.holes(meta, s, entry)), _ => Unit>,
        s => h => Tuple{holes_ok(meta, s, entry, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.diagnose{+path}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.diagnose(meta, s, path)), _ => Unit>,
        s => h => Tuple{keep(meta, s, Dm.Cursor.none{}, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.cost{+target, +top_k}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.cost(meta, s, target, top_k)), _ => Unit>,
        s => h => Tuple{cost_cmd_ok(meta, s, target, top_k, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.hubs{+entry, +top_k}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.hubs(meta, s, entry, top_k)), _ => Unit>,
        s => h => Tuple{hubs_ok(meta, s, entry, top_k, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.why{+name, +entry}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.why(meta, s, name, entry)), _ => Unit>,
        s => h => Tuple{why_ok(meta, s, name, entry, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.suggest{+root, +fuel}:
      (+core, hsk) = inv
      reclaimed(cur, sk, meta, hsk,
        s => Sigma<Inv.turn(files, Dm.Handle.suggest(meta, s, root, fuel)), _ => Unit>,
        s => h => Tuple{suggest_ok(meta, s, root, fuel, files, core, h), Unit{}})
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.status{}:
      (+core, hsk) = inv
      Tuple{status_ok(meta, sk, cur, files, core, hsk), Unit{}}
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.next{+fuel_opt}:
      (+core, hsk) = inv
      Tuple{next_ok(meta, sk, cur, fuel_opt, files, core, hsk), Unit{}}
    case Dm.Demand{+meta, _, _} Dm.Cmd.halt{}:
      (+core, _) = inv
      Tuple{keep(meta, None{}, Dm.Cursor.none{}, files, core, sk_none(meta)), Unit{}}
    case Dm.Demand{+meta, sk, cur} Dm.Cmd.bad{}:
      (+core, hsk) = inv
      Tuple{keep(meta, sk, cur, files, core, hsk), Unit{}}

# The law of check all
# --------------------

def run_snoc(done: List<&2, Dm.Cmd>, +c: Dm.Cmd, -d: Dm.Demand) -> {Sp.Spec.next(Dm.Server.step(Sp.Spec.run(done, d), c)) == Sp.Spec.run(List.append(&2, Dm.Cmd, done, [c]), d) : Dm.Demand}:
  match done:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      run_snoc(rest, c, Sp.Spec.next(Dm.Server.step(d, x)))

def files_snoc(done: List<&2, Dm.Cmd>, +c: Dm.Cmd, +f: L.Files) -> {Sp.Spec.files.step(Sp.Spec.files.from(done, f), c) == Sp.Spec.files.from(List.append(&2, Dm.Cmd, done, [c]), f) : L.Files}:
  match done:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      files_snoc(rest, c, Sp.Spec.files.step(f, x))

# after one more command
def stepped(+done: List<&2, Dm.Cmd>, +c: Dm.Cmd, -d: Dm.Demand, +f: L.Files, s: Step(Sp.Spec.files.from(done, f), c, Sp.Spec.run(done, d))) -> Inv(Sp.Spec.files.from(List.append(&2, Dm.Cmd, done, [c]), f), Sp.Spec.run(List.append(&2, Dm.Cmd, done, [c]), d)):
  (inv, _) = s
  %run_snoc(done, c, d) : Inv(Sp.Spec.files.from(List.append(&2, Dm.Cmd, done, [c]), f), _)
  %files_snoc(done, c, f) : Inv(_, Sp.Spec.next(Dm.Server.step(Sp.Spec.run(done, d), c)))
  inv

def reach_ok(+u: Unit, +f: L.Files, todo: List<&2, Dm.Cmd>, +done: List<&2, Dm.Cmd>, inv: Inv(Sp.Spec.files.from(done, f), Sp.Spec.run(done, Sp.Spec.open(u))))
  -> Inv(Sp.Spec.files.from(todo, Sp.Spec.files.from(done, f)), Sp.Spec.run(todo, Sp.Spec.run(done, Sp.Spec.open(u)))):
  match todo:
    case Nil{}:
      inv
    case Con{+c, +rest}:
      +more = List.append(&2, Dm.Cmd, done, [c])
      %Equal.sym(Dm.Demand, Sp.Spec.next(Dm.Server.step(Sp.Spec.run(done, Sp.Spec.open(u)), c)), Sp.Spec.run(more, Sp.Spec.open(u)), run_snoc(done, c, Sp.Spec.open(u))) : Inv(Sp.Spec.files.from(rest, Sp.Spec.files.step(Sp.Spec.files.from(done, f), c)), Sp.Spec.run(rest, _))
      %Equal.sym(L.Files, Sp.Spec.files.step(Sp.Spec.files.from(done, f), c), Sp.Spec.files.from(more, f), files_snoc(done, c, f)) : Inv(Sp.Spec.files.from(rest, _), Sp.Spec.run(rest, Sp.Spec.run(more, Sp.Spec.open(u))))
      reach_ok(u, f, rest, more, stepped(done, c, Sp.Spec.open(u), f, step_ok(Sp.Spec.run(done, Sp.Spec.open(u)), c, Sp.Spec.files.from(done, f), inv)))

def claim_snd(+files: L.Files, +c: Dm.Cmd, -d: Dm.Demand, s: Step(files, c, d)) -> Claim.cmd(c, files, Sp.Spec.said(Dm.Server.step(d, c))):
  (_, claim) = s
  claim

# the claim of a check, from a first state that holds
def check_at(+u: Unit, +cs: List<&2, Dm.Cmd>, +sc: Dm.Scope, +target: X.Bytes, +fuel: U32, inv: Inv(Sp.Spec.files(Nil{}), Sp.Spec.open(u)))
  -> Claim(sc, False{}, target, Sp.Spec.files(cs), Sp.Spec.said(Dm.Server.step(Sp.Spec.run(cs, Sp.Spec.open(u)), Dm.Cmd.check{sc, target, fuel}))):
  +c : Dm.Cmd = Dm.Cmd.check{sc, target, fuel}
  claim_snd(Sp.Spec.files(cs), c, Sp.Spec.run(cs, Sp.Spec.open(u)), step_ok(Sp.Spec.run(cs, Sp.Spec.open(u)), c, Sp.Spec.files(cs), reach_ok(u, Sp.Spec.files(Nil{}), cs, Nil{}, inv)))

def open_ok(u: Unit) -> Inv(Sp.Spec.files(Nil{}), Sp.Spec.open(u)):
  match u:
    case Unit{}:
      %hostless_is(L.Files.indexed(Nil{})) : Inv(_, Dm.Demand.open())
      Tuple{Tuple{kg_no_host(L.Kept.first(Nil{})), Tuple{{==}, Unit{}}}, Unit{}}

def Sp.check_all_found_is_good(u, cs, target, fuel):
  check_at(u, cs, Dm.Scope.all{}, target, fuel, open_ok(u))

def Sp.check_cone_found_is_good(u, cs, target, fuel):
  check_at(u, cs, Dm.Scope.cone{}, target, fuel, open_ok(u))
