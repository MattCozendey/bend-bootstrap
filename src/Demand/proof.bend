import Base
import ../Book/impl.bend as Bk
import ../Book/Same/impl.bend as Sm
import ../Book/Same/proof.bend as Ps
import ../Incremental/Engine/impl.bend as En
import ../Incremental/Engine/proofs/same.bend as Es
import ../Solver/Core/proofs/solver_edit.bend as Ed
import ../Solver/Core/proofs/edit_law.bend as El
import ../Solver/Core/proofs/solver_work.bend as Wk
import ../Compiler/Build/proofs/kit.bend as K
import ../Compiler/Names/impl.bend as Nm
import ../Compiler/Names/proof.bend as Np
import ../Compiler/shared/wasm/numop.bend as No
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/impl.bend as L
import ../solver_contract/spec.bend as Contract
import ../Solver/spec.bend as D
import ../Solver/Core/solver_laws.bend as Sl
import ../Solver/Core/solver.bend as V
import ../Solver/Core/solver_spec.bend as Ssp
import ../Solver/Core/search.bend as F
import ../Solver/Core/search_book.bend as B
import ../Solver/Core/propose.bend as Pr
import ../Solver/Core/proofs/solver_meets.bend as Me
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
    case Dm.Meta{program, kept, sd, st, so, sr, sh, cs, cn, en, ed, et, el, +rev}:
      ({==}, {==})

# Proofs of check_soundness and check_hints_sound
# -----------------------------------------------

def Sp.check_soundness(i, batch, implied, s, h, fuel, limits):
  Me.page_law(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, i, batch, implied, s, h, fuel, limits)

def Sp.check_hints_sound(i, batch, implied, s, h, fuel, limits):
  Hi.law_hints(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps)(i, batch, implied, s, h, fuel, limits)

# Solver state after a sequence of edits
# --------------------------------------

def same_defs_eq(ds: List<&2, Bk.Def>, es: List<&2, Bk.Def>, +h: {Dm.Solver.same_defs(ds, es) == True{} : Bool}) ->
  {ds == es : List<&2, Bk.Def>}:
  match ds es:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d, ds}:
      K.ff({Nil{} == Con{d, ds} : List<&2, Bk.Def>}, h)
    case Con{d, ds} Nil{}:
      K.ff({Con{d, ds} == Nil{} : List<&2, Bk.Def>}, h)
    case Con{+d, +ds} Con{+e, +es}:
      %some_inj(Bk.Def, d, e, Es.defs.eq(Some{d}, Some{e},
        bool_and_l(En.Def.same(Some{d}, Some{e}), Dm.Solver.same_defs(ds, es), h))) :
        {Con{d, ds} == Con{_, es} : List<&2, Bk.Def>}
      %same_defs_eq(ds, es, bool_and_r(En.Def.same(Some{d}, Some{e}), Dm.Solver.same_defs(ds, es), h)) :
        {Con{d, ds} == Con{d, _} : List<&2, Bk.Def>}
      {==}

def instance_eq(i: D.Instance, j: D.Instance, +h: {Dm.Solver.same_instance(i, j) == True{} : Bool}) ->
  {i == j : D.Instance}:
  match i j:
    case D.Instance{+ds, +ks} D.Instance{+es, +js}:
      %Ps.names.eq(ks, js, bool_and_l(Sm.Names.same(ks, js), Dm.Solver.same_defs(ds, es), h)) :
        {D.Instance{ds, ks} == D.Instance{es, _} : D.Instance}
      %same_defs_eq(ds, es, bool_and_r(Sm.Names.same(ks, js), Dm.Solver.same_defs(ds, es), h)) :
        {D.Instance{ds, ks} == D.Instance{_, ks} : D.Instance}
      {==}

def choose_sound(ok: Bool, sk: F.Kept<B.Kept>, +i: D.Instance, +j: D.Instance, +fuel: U32,
  h: Ssp.Kept.Represents(B.Kept, sk, i), eq: {ok == True{} : Bool} -> {i == j : D.Instance}) ->
  Ssp.Kept.Represents(B.Kept, Dm.Solver.choose(ok, sk, j, fuel), j):
  match ok:
    case True{}:
      %eq({==}) : Ssp.Kept.Represents(B.Kept, sk, _)
      h
    case False{}:
      Tuple{Wk.compiled(j), Ed.none_part(j)}

def compiled_instance(c: V.Compiled, +i: D.Instance, h: Ssp.Represents(c, i)) ->
  {V.Compiled.i(c) == i : D.Instance}:
  match c:
    case V.Compiled{i1, names, bad, whole, over, t, more, turns}:
      match h:
        case Ssp.Compiled.Of{ei, en, eb, eg, ew, eo, tt, ts, us}:
          ei

def validate_sound(sk: F.Kept<B.Kept>, +i: D.Instance, +j: D.Instance, +fuel: U32,
  h: Ssp.Kept.Represents(B.Kept, sk, i)) ->
  Ssp.Kept.Represents(B.Kept, Dm.Solver.validate(sk, j, fuel), j):
  match sk h:
    case F.Kept{+c, held, st} Tuple{+r, stay}:
      choose_sound(Dm.Solver.same_instance(V.Compiled.i(c), j), F.Kept{c, held, st}, i, j, fuel,
        Tuple{r, stay}, e => Equal.trans(D.Instance, i, V.Compiled.i(c), j,
          Equal.sym(D.Instance, V.Compiled.i(c), i, compiled_instance(c, i, r)), instance_eq(V.Compiled.i(c), j, e)))

def replay_valid(cs: List<&2, Sl.Change>, sk: F.Kept<B.Kept>, +i: D.Instance, +j: D.Instance, +fuel: U32,
  h: Ssp.Kept.Represents(B.Kept, sk, i)) ->
  Ssp.Kept.Represents(B.Kept, Dm.Solver.validate(Dm.Solver.apply_changes(cs, sk), j, fuel), j):
  match cs:
    case Nil{}:
      validate_sound(sk, i, j, fuel, h)
    case Con{+change, rest}:
      match sk h:
        case F.Kept{+c, held, st} Tuple{r, _}:
          replay_valid(rest, F.Solver.edit(~B.Kept, ~Pr.Propose.edit, F.Kept{c, held, st}, change),
            Sl.Instance.change(i, change), j, fuel,
            Tuple{El.edited(c, i, change, r), Ed.none_part(Sl.Instance.change(i, change))})

def Prior(sk: Maybe<&1, F.Kept<B.Kept>>, i: D.Instance) -> Type:
  match sk:
    case None{}:
      Unit
    case Some{k}:
      Ssp.Kept.Represents(B.Kept, k, i)

def sync_fresh(can_edit: Bool, +cs: List<&2, Sl.Change>, sk: Maybe<&1, F.Kept<B.Kept>>,
  +ds: List<&2, Bk.Def>, +open: List<&2, X.Bytes>, +fuel: U32, +i: D.Instance, h: Prior(sk, i)) ->
  Ssp.Kept.Represents(B.Kept, Dm.Solver.sync(can_edit, cs, sk, ds, open, fuel), D.Instance{ds, open}):
  match can_edit sk:
    case True{} Some{k}:
      replay_valid(cs, k, i, D.Instance{ds, open}, fuel, h)
    case True{} None{}:
      Tuple{Wk.compiled(D.Instance{ds, open}), Ed.none_part(D.Instance{ds, open})}
    case False{} Some{_}:
      Tuple{Wk.compiled(D.Instance{ds, open}), Ed.none_part(D.Instance{ds, open})}
    case False{} None{}:
      Tuple{Wk.compiled(D.Instance{ds, open}), Ed.none_part(D.Instance{ds, open})}
