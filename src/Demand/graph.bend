import Base
import ../Shared/shared.bend as Sd
import ../Compiler/Names/impl.bend as Nm
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Load/index.bend as I
import ../Front/Load/reach.bend as R
import ../Front/Load/impl.bend as L
import ../Shared/tree.bend as Tr
import ../Shared/set.bend as Se
import ../Shared/sort.bend as So

# Reach graph and traceability
# ============================
#
# Pure Bend graph queries over Front/Load's indexed files and R.Memo:
#   Path.find    shortest path in an item-ID adjacency table (BFS)
#   Reach.path   shortest path of qualified def names from entry to target (why)
#   Reach.cone   cone def count and byte size for a target def (cost)
#   Reach.hubs   reverse-reach counts, dominator counts and direct callers (hubs)
#   Reach.holes  ?TODOs and unfilled laws ranked by reverse-reach and cone size (holes/remaining)

# Types
# -----

def Adj() -> Data:
  Tr.Tree<Maybe<&2, List<&2, U32>>>

# cone metrics for a def: reached item count, total source bytes, and reached item IDs
type Cone is Data:
  Cone{defs: U32, bytes: U32, items: List<&2, U32>}

# hub entry for a def in an entry's reach
type Hub is Data:
  Hub{name: X.Bytes, rev_reach: U32, dom_count: U32, callers: U32}

# kind of remaining proof obligation
type HoleKind is Data:
  HoleKind.todo{}
  HoleKind.law{}

# a remaining hole (?TODO or unfilled law), with location and impact metrics
type Hole is Data:
  Hole{name: X.Bytes, path: X.Bytes, at: U32, kind: HoleKind, rev_reach: U32, cone_defs: U32}

# Utilities
# ---------

def Graph.fuel() -> Nat:
  U32.to_nat(1000000)

def U32s.len(xs: List<&2, U32>, +acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, r}:
      U32s.len(r, U32.add(acc, 1))

def Tab.u32(t: Tr.Tree<Maybe<&2, U32>>, k: U32, fallback: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, t, k), fallback)

def Adj.get(adj: Adj(), u: U32) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, Tr.Tree.get(~List<&2, U32>, adj, u), Nil{})

def Edge.has(adj: Adj(), u: U32, v: U32) -> Bool:
  Se.U32s.has(Adj.get(adj, u), v)

def Pack.len(p: X.Pack, +acc: U32) -> U32:
  match p:
    case X.Pack.end{}:
      acc
    case X.Pack.eight{_, _, r}:
      Pack.len(r, U32.add(acc, 8))
    case X.Pack.one{_, r}:
      Pack.len(r, U32.add(acc, 1))

def File.len.of(m: Maybe<&2, X.Pack>) -> U32:
  match m:
    case Some{p}:
      Pack.len(p, 0)
    case None{}:
      0

def File.len(texts: Nm.Trie<X.Pack>, path: X.Bytes) -> U32:
  File.len.of(Nm.Trie.get(X.Pack, path, texts))

# Shortest path (BFS)
# -------------------

# state after enqueueing unseen neighbors of u onto back
type Enq is Data:
  Enq{seen: Se.Keys(), back: List<&2, List<&2, U32>>}

def Enq.step(met: Bool, +v: U32, +path: List<&2, U32>, seen: Se.Keys(), back: List<&2, List<&2, U32>>) -> Enq:
  match met:
    case True{}:
      Enq{seen, back}
    case False{}:
      Enq{Se.Keys.add(seen, v), Con{Con{v, path}, back}}

def Enq.all(vs: List<&2, U32>, +path: List<&2, U32>, e: Enq) -> Enq:
  match vs e:
    case Nil{} e:
      e
    case Con{+v, rest} Enq{+seen, back}:
      Enq.all(rest, path, Enq.step(Se.Keys.has(seen, v), v, path, seen, back))

# one BFS expansion step, returning either the found path or the next queue state
type BfsStep is Data:
  BfsStep.found{path: List<&2, U32>}
  BfsStep.next{seen: Se.Keys(), front: List<&2, List<&2, U32>>, back: List<&2, List<&2, U32>>}

def BfsStep.of_enq(e: Enq, more: List<&2, List<&2, U32>>) -> BfsStep:
  match e:
    case Enq{seen, back}:
      BfsStep.next{seen, more, back}

def BfsStep.if(hit: Bool, +adj: Adj(), +u: U32, +rest: List<&2, U32>, seen: Se.Keys(), more: List<&2, List<&2, U32>>, back: List<&2, List<&2, U32>>) -> BfsStep:
  match hit:
    case True{}:
      BfsStep.found{List.reverse(&2, U32, Con{u, rest})}
    case False{}:
      BfsStep.of_enq(Enq.all(Adj.get(adj, u), Con{u, rest}, Enq{Se.Keys.add(seen, u), back}), more)

def Path.bfs.step(st: BfsStep, go: Se.Keys() -> List<&2, List<&2, U32>> -> List<&2, List<&2, U32>> -> Maybe<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match st:
    case BfsStep.found{path}:
      Some{path}
    case BfsStep.next{seen, front, back}:
      go(seen, front, back)

# BFS over adj using a two-list queue (front, back) of reversed paths starting at start
def Path.bfs.go(fuel: Nat, +adj: Adj(), +goal: U32, seen: Se.Keys(), front: List<&2, List<&2, U32>>, back: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match fuel front back:
    case 0n _ _:
      None{}
    case 1n+_ Nil{} Nil{}:
      None{}
    case 1n+p Nil{} Con{b, bs}:
      Path.bfs.go(p, adj, goal, seen, List.reverse(&2, List<&2, U32>, Con{b, bs}), Nil{})
    case 1n+p Con{Nil{}, more} back:
      Path.bfs.go(p, adj, goal, seen, more, back)
    case 1n+p Con{Con{+u, +rest}, more} back:
      Path.bfs.step(BfsStep.if(U32.is_eq(u, goal), adj, u, rest, seen, more, back), s => f => b => Path.bfs.go(p, adj, goal, s, f, b))

def Path.bfs(fuel: Nat, adj: Adj(), +start: U32, goal: U32) -> Maybe<&2, List<&2, U32>>:
  Path.bfs.go(fuel, adj, goal, Tr.Tree.none{}, [[start]], Nil{})

# shortest path from start to goal in adj, if reachable within Graph.fuel() steps
def Path.find(adj: Adj(), +start: U32, goal: U32) -> Maybe<&2, List<&2, U32>>:
  Path.bfs(Graph.fuel(), adj, start, goal)

# Memo helpers
# ------------

def Memo.ensure(k: L.Kept) -> Maybe<&2, R.Memo>:
  match k:
    case L.Kept{_, _, Some{m}}:
      Some{m}
    case L.Kept{_, Some{ss}, None{}}:
      Some{R.Memo.of(L.Steps.scans(ss))}
    case L.Kept{f, None{}, None{}}:
      Maybe.map(&2, List<&2, L.Step>, R.Memo, ss => R.Memo.of(L.Steps.scans(ss)), L.Files.scans(f))

def Memo.with(k: L.Kept, m: R.Memo) -> L.Kept:
  match k:
    case L.Kept{f, ss, _}:
      L.Kept{f, ss, Some{m}}

def Memo.edges(m: R.Memo) -> Adj():
  match m:
    case R.Memo{_, _, _, edges}:
      edges

def Memo.known(m: R.Memo) -> R.Known:
  match m:
    case R.Memo{b, _, _, _}:
      b

def Memo.scans(m: R.Memo) -> List<&2, R.Scan>:
  match m:
    case R.Memo{_, _, fs, _}:
      fs

def Memo.files(m: R.Memo) -> Tr.Tree<Maybe<&2, R.Scan>>:
  match m:
    case R.Memo{_, files, _, _}:
      files

def Items.nth(xs: List<&2, I.Item>, n: Nat) -> Maybe<&2, I.Item>:
  match xs n:
    case Con{x, _} 0n:
      Some{x}
    case Con{_, r} 1n+p:
      Items.nth(r, p)
    case Nil{} _:
      None{}

def Item.first_decl(xs: List<&2, I.Decl>) -> Maybe<&2, X.Bytes>:
  match xs:
    case Con{I.Decl{k, _}, _}:
      Some{k}
    case Nil{}:
      None{}

def Item.name.decl(d: Maybe<&2, X.Bytes>, ns: X.Bytes, path: X.Bytes, at: U32) -> X.Bytes:
  match d:
    case Some{k}:
      R.Qual(ns, k)
    case None{}:
      X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.num(at)))

def Item.name.of(ns: X.Bytes, path: X.Bytes, at: U32, it: Maybe<&2, I.Item>) -> X.Bytes:
  match it:
    case Some{I.Item{_, ds}}:
      Item.name.decl(Item.first_decl(ds), ns, path, at)
    case None{}:
      X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.num(at)))

def Item.name.scan(s: Maybe<&2, R.Scan>, +i: U32, +at: U32, first: U32) -> X.Bytes:
  match s:
    case Some{R.Scan{path, ns, _, xs, _}}:
      Item.name.of(ns, path, at, Items.nth(xs, U32.to_nat(U32.sub(i, first))))
    case None{}:
      X.Bytes.num(i)

def Item.name.ref(r: Maybe<&2, R.Ref>, files: Tr.Tree<Maybe<&2, R.Scan>>, +i: U32) -> X.Bytes:
  match r:
    case Some{R.Ref{f, at, _, first}}:
      Item.name.scan(Tr.Tree.get(~R.Scan, files, f), i, at, first)
    case None{}:
      X.Bytes.num(i)

# qualified name of item ID i in memo m
def Item.name(m: R.Memo, +i: U32) -> X.Bytes:
  match m:
    case R.Memo{b, files, _, _}:
      Item.name.ref(R.Known.ref(b, i), files, i)

type NameAcc is Data:
  NameAcc{n: U32, tab: Tr.Tree<Maybe<&2, X.Bytes>>}

def Scan.names.go(xs: List<&2, I.Item>, +ns: X.Bytes, +path: X.Bytes, +i: U32, tab: Tr.Tree<Maybe<&2, X.Bytes>>) -> NameAcc:
  match xs:
    case Nil{}:
      NameAcc{i, tab}
    case Con{I.Item{at, ds}, r}:
      Scan.names.go(r, ns, path, U32.add(i, 1), Tr.Tree.add(~X.Bytes, tab, i, Item.name.decl(Item.first_decl(ds), ns, path, at)))

def Scans.names.step(a: NameAcc, go: U32 -> Tr.Tree<Maybe<&2, X.Bytes>> -> Tr.Tree<Maybe<&2, X.Bytes>>) -> Tr.Tree<Maybe<&2, X.Bytes>>:
  match a:
    case NameAcc{i, tab}:
      go(i, tab)

def Scans.names.go(fs: List<&2, R.Scan>, +i: U32, tab: Tr.Tree<Maybe<&2, X.Bytes>>) -> Tr.Tree<Maybe<&2, X.Bytes>>:
  match fs:
    case Nil{}:
      tab
    case Con{R.Scan{path, ns, _, xs, _}, rest}:
      Scans.names.step(Scan.names.go(xs, ns, path, i, tab), n => t => Scans.names.go(rest, n, t))

# pre-indexed qualified name table over all items in memo m
def Memo.name_tab(m: R.Memo) -> Tr.Tree<Maybe<&2, X.Bytes>>:
  Scans.names.go(Memo.scans(m), 0, Tr.Tree.none{})

def Item.name_at.of(hit: Maybe<&2, X.Bytes>, i: U32) -> X.Bytes:
  match hit:
    case Some{name}:
      name
    case None{}:
      X.Bytes.num(i)

def Item.name_at(tab: Tr.Tree<Maybe<&2, X.Bytes>>, +i: U32) -> X.Bytes:
  Item.name_at.of(Tr.Tree.get(~X.Bytes, tab, i), i)

# file path, byte offset and byte size of item ID i
type Loc is Data:
  Loc{path: X.Bytes, at: U32, bytes: U32}

def Item.loc.end(is_last: Bool, texts: Nm.Trie<X.Pack>, path: X.Bytes, next: U32) -> U32:
  match is_last:
    case True{}:
      File.len(texts, path)
    case False{}:
      next

def Item.loc.scan(s: Maybe<&2, R.Scan>, texts: Nm.Trie<X.Pack>, +at: U32, +next: U32) -> Loc:
  match s:
    case Some{R.Scan{+path, _, _, _, _}}:
      +end = Item.loc.end(U32.is_eq(next, 4294967295), texts, path, next)
      Loc{path, at, Bool.pick(U32, U32.is_ge(end, at), U32.sub(end, at), 0)}
    case None{}:
      Loc{Nil{}, at, 0}

def Item.loc.ref(r: Maybe<&2, R.Ref>, files: Tr.Tree<Maybe<&2, R.Scan>>, texts: Nm.Trie<X.Pack>) -> Loc:
  match r:
    case Some{R.Ref{f, at, next, _}}:
      Item.loc.scan(Tr.Tree.get(~R.Scan, files, f), texts, at, next)
    case None{}:
      Loc{Nil{}, 0, 0}

def Item.loc(m: R.Memo, texts: Nm.Trie<X.Pack>, i: U32) -> Loc:
  match m:
    case R.Memo{b, files, _, _}:
      Item.loc.ref(R.Known.ref(b, i), files, texts)

def Item.pos.scan(s: Maybe<&2, R.Scan>, at: U32) -> Loc:
  match s:
    case Some{R.Scan{path, _, _, _, _}}:
      Loc{path, at, 0}
    case None{}:
      Loc{Nil{}, at, 0}

def Item.pos.ref(r: Maybe<&2, R.Ref>, files: Tr.Tree<Maybe<&2, R.Scan>>) -> Loc:
  match r:
    case Some{R.Ref{f, at, _, _}}:
      Item.pos.scan(Tr.Tree.get(~R.Scan, files, f), at)
    case None{}:
      Loc{Nil{}, 0, 0}

def Item.pos(m: R.Memo, i: U32) -> Loc:
  match m:
    case R.Memo{b, files, _, _}:
      Item.pos.ref(R.Known.ref(b, i), files)

# Filling reach edges
# -------------------

type Fill is Data:
  Fill{seen: Se.Keys(), order: List<&2, U32>, texts: Tr.Tree<Maybe<&2, X.Bytes>>, todo: List<&2, U32>, edges: Adj()}

def Fill.visit(+i: U32, r: Maybe<&2, R.Ref>, m: Maybe<&2, R.Scan>, w: Fill, +d: R.Decls(), +fs: Nm.Trie<X.Pack>) -> Fill:
  match r m w:
    case Some{R.Ref{_, _, _, +first}} Some{R.Scan{+path, +ns, +al, +xs, _}} Fill{seen, order, +texts, todo, edges}:
      +t = R.Texts.of(Tr.Tree.get(~X.Bytes, texts, i), i, first, xs, path, fs, texts)
      +ts = R.Tokens.go(1000000000n, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, t, i), Nil{}), Nil{})
      +es = R.Ids.all(ts, ns, al, d, Nil{})
      Fill{seen, order, t, List.append(&2, U32, es, todo), Tr.Tree.add(~List<&2, U32>, edges, i, es)}
    case _ _ w:
      w

def Fill.step(em: Maybe<&2, List<&2, U32>>, +i: U32, w: Fill, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs: Nm.Trie<X.Pack>) -> Fill:
  match em w:
    case Some{es} Fill{seen, order, texts, todo, edges}:
      Fill{seen, order, texts, List.append(&2, U32, es, todo), edges}
    case None{} w:
      +r = R.Known.ref(b, i)
      Fill.visit(i, r, R.Ref.file(r, files), w, R.Known.decls(b), fs)

def Fill.at(met: Bool, +i: U32, w: Fill, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs: Nm.Trie<X.Pack>) -> Fill:
  match met w:
    case True{} w:
      w
    case False{} Fill{seen, order, texts, todo, +edges}:
      Fill.step(Tr.Tree.get(~List<&2, U32>, edges, i), i, Fill{Se.Keys.add(seen, i), Con{i, order}, texts, todo, edges}, b, files, fs)

def Fill.go(n: Nat, w: Fill, +b: R.Known, +files: Tr.Tree<Maybe<&2, R.Scan>>, +fs: Nm.Trie<X.Pack>) -> Fill:
  match n w:
    case 1n+p Fill{+seen, order, texts, Con{+i, rest}, edges}:
      Fill.go(p, Fill.at(Se.Keys.has(seen, i), i, Fill{seen, order, texts, rest, edges}, b, files, fs), b, files, fs)
    case _ w:
      w

# result of filling reach from roots: updated memo and reached item IDs
type Filled is Data:
  Filled{m: R.Memo, items: List<&2, U32>, seen: Se.Keys()}

def Fill.done(w: Fill, b: R.Known, files: Tr.Tree<Maybe<&2, R.Scan>>, fs: List<&2, R.Scan>) -> Filled:
  match w:
    case Fill{seen, order, _, _, edges}:
      Filled{R.Memo{b, files, fs, edges}, List.reverse(&2, U32, order), seen}

def Memo.fill_ids(m: R.Memo, +texts: Nm.Trie<X.Pack>, roots: List<&2, U32>) -> Filled:
  match m:
    case R.Memo{+b, +files, +fs, edges}:
      Fill.done(Fill.go(Graph.fuel(), Fill{Tr.Tree.none{}, Nil{}, Tr.Tree.none{}, roots, edges}, b, files, texts), b, files, fs)

def Memo.fill(+m: R.Memo, +texts: Nm.Trie<X.Pack>, roots: List<&2, X.Bytes>) -> Filled:
  Memo.fill_ids(m, texts, R.Ids.of(roots, R.Known.decls(Memo.known(m)), Nil{}))

def Memo.ids(m: R.Memo, +name: X.Bytes) -> List<&2, U32>:
  R.Ids.of([name], R.Known.decls(Memo.known(m)), Nil{})

# Reach.path (why)
# ----------------

def Opt.or(-A: Data, a: Maybe<&2, A>, b: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b(Unit{})

def Path.try_goals(+adj: Adj(), +s: U32, goals: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match goals:
    case Nil{}:
      None{}
    case Con{g, rest}:
      Opt.or(List<&2, U32>, Path.find(adj, s, g), u => Path.try_goals(adj, s, rest))

def Path.try_starts(+adj: Adj(), starts: List<&2, U32>, +goals: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match starts:
    case Nil{}:
      None{}
    case Con{s, rest}:
      Opt.or(List<&2, U32>, Path.try_goals(adj, s, goals), u => Path.try_starts(adj, rest, goals))

def Items.names(+m: R.Memo, ids: List<&2, U32>) -> List<&2, X.Bytes>:
  match ids:
    case Nil{}:
      Nil{}
    case Con{i, r}:
      Con{Item.name(m, i), Items.names(m, r)}

type PathRes is Data:
  PathRes{m: R.Memo, path: Maybe<&2, List<&2, X.Bytes>>}

def Reach.path.of(f: Filled, starts: List<&2, U32>, goals: List<&2, U32>) -> PathRes:
  match f:
    case Filled{+m1, _, _}:
      PathRes{m1, Maybe.map(&2, List<&2, U32>, List<&2, X.Bytes>, ids => Items.names(m1, ids), Path.try_starts(Memo.edges(m1), starts, goals))}

# shortest path of qualified def names from entry to target
def Reach.path(+m: R.Memo, +texts: Nm.Trie<X.Pack>, +entry: X.Bytes, +target: X.Bytes) -> PathRes:
  +starts = Memo.ids(m, entry)
  +goals = Memo.ids(m, target)
  Reach.path.of(Memo.fill_ids(m, texts, starts), starts, goals)

# Reach.cone (cost)
# -----------------

def Loc.bytes(l: Loc) -> U32:
  match l:
    case Loc{_, _, sz}:
      sz

def Cone.bytes(+m: R.Memo, +texts: Nm.Trie<X.Pack>, ids: List<&2, U32>, +acc: U32) -> U32:
  match ids:
    case Nil{}:
      acc
    case Con{i, r}:
      Cone.bytes(m, texts, r, U32.add(acc, Loc.bytes(Item.loc(m, texts, i))))

type ConeRes is Data:
  ConeRes{m: R.Memo, cone: Cone}

def Reach.cone.of(f: Filled, texts: Nm.Trie<X.Pack>) -> ConeRes:
  match f:
    case Filled{+m1, +items, _}:
      ConeRes{m1, Cone{U32s.len(items, 0), Cone.bytes(m1, texts, items, 0), items}}

def Reach.cone(+m: R.Memo, +texts: Nm.Trie<X.Pack>, +target: X.Bytes) -> ConeRes:
  Reach.cone.of(Memo.fill(m, texts, [target]), texts)

# Reach.hubs (dominators + reverse-reach)
# ---------------------------------------

type DfsFrame is Data:
  DfsFrame.enter{u: U32}
  DfsFrame.exit{u: U32}

type Dfs is Data:
  Dfs{seen: Se.Keys(), post: List<&2, U32>, preds: Adj(), in_deg: Tr.Tree<Maybe<&2, U32>>}

type PushRes is Data:
  PushRes{stack: List<&2, DfsFrame>, preds: Adj(), in_deg: Tr.Tree<Maybe<&2, U32>>}

def Dfs.push_edges(vs: List<&2, U32>, +u: U32, stack: List<&2, DfsFrame>, +preds: Adj(), +in_deg: Tr.Tree<Maybe<&2, U32>>) -> PushRes:
  match vs:
    case Nil{}:
      PushRes{stack, preds, in_deg}
    case Con{+v, rest}:
      +p1 = Tr.Tree.add(~List<&2, U32>, preds, v, Con{u, Adj.get(preds, v)})
      +d1 = Tr.Tree.add(~U32, in_deg, v, U32.add(Tab.u32(in_deg, v, 0), 1))
      Dfs.push_edges(rest, u, Con{DfsFrame.enter{v}, stack}, p1, d1)

type EnterRes is Data:
  EnterRes{stack: List<&2, DfsFrame>, st: Dfs}

def Dfs.enter.of(pr: PushRes, seen: Se.Keys(), post: List<&2, U32>, u: U32) -> EnterRes:
  match pr:
    case PushRes{s1, p1, d1}:
      EnterRes{s1, Dfs{Se.Keys.add(seen, u), post, p1, d1}}

def Dfs.enter(met: Bool, +u: U32, +adj: Adj(), stack: List<&2, DfsFrame>, st: Dfs) -> EnterRes:
  match met st:
    case True{} st:
      EnterRes{stack, st}
    case False{} Dfs{seen, post, preds, in_deg}:
      Dfs.enter.of(Dfs.push_edges(Adj.get(adj, u), u, Con{DfsFrame.exit{u}, stack}, preds, in_deg), seen, post, u)

def Dfs.step(er: EnterRes, go: List<&2, DfsFrame> -> Dfs -> Dfs) -> Dfs:
  match er:
    case EnterRes{s1, st1}:
      go(s1, st1)

def Dfs.go(fuel: Nat, +adj: Adj(), stack: List<&2, DfsFrame>, st: Dfs) -> Dfs:
  match fuel stack st:
    case 0n _ st:
      st
    case _ Nil{} st:
      st
    case 1n+p Con{DfsFrame.exit{u}, rest} Dfs{seen, post, preds, in_deg}:
      Dfs.go(p, adj, rest, Dfs{seen, Con{u, post}, preds, in_deg})
    case 1n+p Con{DfsFrame.enter{+u}, rest} Dfs{+seen, post, preds, in_deg}:
      Dfs.step(Dfs.enter(Se.Keys.has(seen, u), u, adj, rest, Dfs{seen, post, preds, in_deg}), s1 => st1 => Dfs.go(p, adj, s1, st1))

def Rpo.index(rpo: List<&2, U32>, +idx: U32, t: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match rpo:
    case Nil{}:
      t
    case Con{u, rest}:
      Rpo.index(rest, U32.add(idx, 1), Tr.Tree.add(~U32, t, u, idx))

# Cooper-Harvey-Kennedy intersect of two nodes using RPO numbers
def Dom.inter.pick(gt: Bool, +b1: U32, +b2: U32, +r1: U32, +r2: U32, +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>, go: U32 -> U32 -> U32 -> U32 -> U32) -> U32:
  match gt:
    case True{}:
      +n1 = Tab.u32(idom, b1, b1)
      go(n1, b2, Tab.u32(rpo, n1, 0), r2)
    case False{}:
      +n2 = Tab.u32(idom, b2, b2)
      go(b1, n2, r1, Tab.u32(rpo, n2, 0))

def Dom.inter.eq(same: Bool, +b1: U32, +b2: U32, +r1: U32, +r2: U32, +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>, go: U32 -> U32 -> U32 -> U32 -> U32) -> U32:
  match same:
    case True{}:
      b1
    case False{}:
      Dom.inter.pick(U32.is_gt(r1, r2), b1, b2, r1, r2, rpo, idom, go)

def Dom.inter.step(fuel: Nat, +b1: U32, +b2: U32, +r1: U32, +r2: U32, +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>) -> U32:
  match fuel:
    case 0n:
      b1
    case 1n+p:
      Dom.inter.eq(U32.is_eq(b1, b2), b1, b2, r1, r2, rpo, idom, x1 => x2 => y1 => y2 => Dom.inter.step(p, x1, x2, y1, y2, rpo, idom))

def Dom.inter(+b1: U32, +b2: U32, +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>) -> U32:
  Dom.inter.step(2048n, b1, b2, Tab.u32(rpo, b1, 0), Tab.u32(rpo, b2, 0), rpo, idom)

def Dom.fold_one(m: Maybe<&2, U32>, +p: U32, +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m acc:
    case None{} acc:
      acc
    case Some{_} None{}:
      Some{p}
    case Some{_} Some{cur}:
      Some{Dom.inter(p, cur, rpo, idom)}

def Dom.fold_preds(ps: List<&2, U32>, +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>, acc: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ps:
    case Nil{}:
      acc
    case Con{+p, rest}:
      Dom.fold_preds(rest, rpo, idom, Dom.fold_one(Tr.Tree.get(~U32, idom, p), p, rpo, idom, acc))

type DomPass is Data:
  DomPass{idom: Tr.Tree<Maybe<&2, U32>>, changed: Bool}

def Dom.update.eq(same: Bool, u: U32, new_id: U32, idom: Tr.Tree<Maybe<&2, U32>>, changed: Bool) -> DomPass:
  match same:
    case True{}:
      DomPass{idom, changed}
    case False{}:
      DomPass{Tr.Tree.add(~U32, idom, u, new_id), True{}}

def Dom.update.of(m: Maybe<&2, U32>, u: U32, +new_id: U32, idom: Tr.Tree<Maybe<&2, U32>>, changed: Bool) -> DomPass:
  match m:
    case Some{old}:
      Dom.update.eq(U32.is_eq(old, new_id), u, new_id, idom, changed)
    case None{}:
      DomPass{Tr.Tree.add(~U32, idom, u, new_id), True{}}

def Dom.update(+u: U32, +new_id: U32, +idom: Tr.Tree<Maybe<&2, U32>>, changed: Bool) -> DomPass:
  Dom.update.of(Tr.Tree.get(~U32, idom, u), u, new_id, idom, changed)

def Dom.pass.of(m: Maybe<&2, U32>, u: U32, idom: Tr.Tree<Maybe<&2, U32>>, changed: Bool) -> DomPass:
  match m:
    case Some{new_id}:
      Dom.update(u, new_id, idom, changed)
    case None{}:
      DomPass{idom, changed}

def Dom.pass.node(is_root: Bool, +u: U32, +preds: Adj(), +rpo: Tr.Tree<Maybe<&2, U32>>, +idom: Tr.Tree<Maybe<&2, U32>>, changed: Bool) -> DomPass:
  match is_root:
    case True{}:
      DomPass{idom, changed}
    case False{}:
      Dom.pass.of(Dom.fold_preds(Adj.get(preds, u), rpo, idom, None{}), u, idom, changed)

def Dom.pass(nodes: List<&2, U32>, +root: U32, +preds: Adj(), +rpo: Tr.Tree<Maybe<&2, U32>>, dp: DomPass) -> DomPass:
  match nodes dp:
    case Nil{} dp:
      dp
    case Con{+u, rest} DomPass{idom, changed}:
      Dom.pass(rest, root, preds, rpo, Dom.pass.node(U32.is_eq(u, root), u, preds, rpo, idom, changed))

def Dom.fix.of(dp: DomPass, go: Tr.Tree<Maybe<&2, U32>> -> Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match dp:
    case DomPass{id1, False{}}:
      id1
    case DomPass{id1, True{}}:
      go(id1)

def Dom.fix(iters: Nat, +rpo_list: List<&2, U32>, +root: U32, +preds: Adj(), +rpo: Tr.Tree<Maybe<&2, U32>>, idom: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match iters:
    case 0n:
      idom
    case 1n+p:
      Dom.fix.of(Dom.pass(rpo_list, root, preds, rpo, DomPass{idom, False{}}), id1 => Dom.fix(p, rpo_list, root, preds, rpo, id1))

def Dom.sizes.add(m: Maybe<&2, U32>, own: U32, +sz1: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match m:
    case Some{+p}:
      Tr.Tree.add(~U32, sz1, p, U32.add(Tab.u32(sz1, p, 0), own))
    case None{}:
      sz1

def Dom.sizes.step(is_root: Bool, u: U32, own: U32, idom: Tr.Tree<Maybe<&2, U32>>, sz1: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match is_root:
    case True{}:
      sz1
    case False{}:
      Dom.sizes.add(Tr.Tree.get(~U32, idom, u), own, sz1)

def Dom.sizes(post_rev: List<&2, U32>, +root: U32, +idom: Tr.Tree<Maybe<&2, U32>>, +sz: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match post_rev:
    case Nil{}:
      sz
    case Con{+u, rest}:
      +own = U32.add(Tab.u32(sz, u, 0), 1)
      +sz1 = Tr.Tree.add(~U32, sz, u, own)
      Dom.sizes(rest, root, idom, Dom.sizes.step(U32.is_eq(u, root), u, own, idom, sz1))

# count nodes reachable from v in reverse graph preds (exact reverse-reach count)
def Rev.bfs.step(met: Bool, +u: U32, +preds: Adj(), seen: Se.Keys(), rest: List<&2, U32>, +acc: U32, go: Se.Keys() -> List<&2, U32> -> U32 -> U32) -> U32:
  match met:
    case True{}:
      go(seen, rest, acc)
    case False{}:
      go(Se.Keys.add(seen, u), List.append(&2, U32, Adj.get(preds, u), rest), U32.add(acc, 1))

def Rev.bfs(fuel: Nat, +preds: Adj(), +seen: Se.Keys(), todo: List<&2, U32>, +acc: U32) -> U32:
  match fuel todo:
    case 0n _:
      acc
    case _ Nil{}:
      acc
    case 1n+p Con{+u, rest}:
      Rev.bfs.step(Se.Keys.has(seen, u), u, preds, seen, rest, acc, s => t => a => Rev.bfs(p, preds, s, t, a))

def Rev.count(+preds: Adj(), +v: U32) -> U32:
  Rev.bfs(Graph.fuel(), preds, Tr.Tree.none{}, [v], 0)

type Cand is Data:
  Cand{id: U32, dom: U32, callers: U32}

def Cand.gt(a: Cand, b: Cand) -> Bool:
  match a b:
    case Cand{_, +d1, c1} Cand{_, +d2, c2}:
      Bool.or(U32.is_gt(d1, d2), Bool.and(U32.is_eq(d1, d2), U32.is_gt(c1, c2)))

def Cand.map(ids: List<&2, U32>, +doms: Tr.Tree<Maybe<&2, U32>>, +in_deg: Tr.Tree<Maybe<&2, U32>>) -> List<&2, Cand>:
  match ids:
    case Nil{}:
      Nil{}
    case Con{+u, rest}:
      Con{Cand{u, Tab.u32(doms, u, 1), Tab.u32(in_deg, u, 0)}, Cand.map(rest, doms, in_deg)}

def Hub.gt(a: Hub, b: Hub) -> Bool:
  match a b:
    case Hub{_, +r1, +d1, c1} Hub{_, +r2, +d2, c2}:
      Bool.or(U32.is_gt(r1, r2), Bool.and(U32.is_eq(r1, r2), Bool.or(U32.is_gt(d1, d2), Bool.and(U32.is_eq(d1, d2), U32.is_gt(c1, c2)))))

def Hubs.map(cs: List<&2, Cand>, +m: R.Memo, +preds: Adj()) -> List<&2, Hub>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Cand{+u, dom, callers}, rest}:
      Con{Hub{Item.name(m, u), Rev.count(preds, u), dom, callers}, Hubs.map(rest, m, preds)}

type HubsRes is Data:
  HubsRes{m: R.Memo, hubs: List<&2, Hub>}

def Reach.hubs.dfs(d: Dfs, +m: R.Memo, +root: U32, +top_k: U32) -> List<&2, Hub>:
  match d:
    case Dfs{_, +rpo_list, +preds, +in_deg}:
      +rpo_idx = Rpo.index(rpo_list, 0, Tr.Tree.none{})
      +idom = Dom.fix(16n, rpo_list, root, preds, rpo_idx, Tr.Tree.add(~U32, Tr.Tree.none{}, root, root))
      +doms = Dom.sizes(List.reverse(&2, U32, rpo_list), root, idom, Tr.Tree.none{})
      +cand_n = U32.to_nat(U32.max(U32.mul(top_k, 2), 32))
      +cands = List.take(&2, Cand, So.Sort.by(~Cand, ~Cand.gt, Cand.map(rpo_list, doms, in_deg)), cand_n)
      List.take(&2, Hub, So.Sort.by(~Hub, ~Hub.gt, Hubs.map(cands, m, preds)), U32.to_nat(top_k))

def Reach.hubs.root(+m: R.Memo, +root: U32, +top_k: U32) -> List<&2, Hub>:
  Reach.hubs.dfs(Dfs.go(Graph.fuel(), Memo.edges(m), [DfsFrame.enter{root}], Dfs{Tr.Tree.none{}, Nil{}, Tr.Tree.none{}, Tr.Tree.none{}}), m, root, top_k)

def Reach.hubs.of(f: Filled, root: U32, top_k: U32) -> HubsRes:
  match f:
    case Filled{+m1, _, _}:
      HubsRes{m1, Reach.hubs.root(m1, root, top_k)}

def Reach.hubs.starts(starts: List<&2, U32>, +m: R.Memo, +texts: Nm.Trie<X.Pack>, +top_k: U32) -> HubsRes:
  match starts:
    case Nil{}:
      HubsRes{m, Nil{}}
    case Con{+root, rest}:
      Reach.hubs.of(Memo.fill_ids(m, texts, Con{root, rest}), root, top_k)

# top_k hubs in entry's reach ranked by reverse-reach, dominator count, and direct callers
def Reach.hubs(+m: R.Memo, +texts: Nm.Trie<X.Pack>, +entry: X.Bytes, +top_k: U32) -> HubsRes:
  Reach.hubs.starts(Memo.ids(m, entry), m, texts, top_k)

# Reach.holes (holes / remaining)
# -------------------------------

def Bool.or_else(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

# scan bytes for ?TODO outside # comments
def Bytes.has_todo.go(n: Nat, +bs: X.Bytes, +in_com: Bool) -> Bool:
  match n bs in_com:
    case 0n _ _:
      False{}
    case _ Nil{} _:
      False{}
    case 1n+p Con{b, r} True{}:
      Bytes.has_todo.go(p, r, Bool.not(U32.is_eq(Sd.Byte.to_u32(b), 10)))
    case 1n+p Con{+b, +r} False{}:
      +c = Sd.Byte.to_u32(b)
      Bool.or_else(Bool.and(U32.is_eq(c, 63), X.Bytes.starts("TODO", r)), u => Bytes.has_todo.go(p, r, U32.is_eq(c, 35)))

def Bytes.has_todo(+bs: X.Bytes) -> Bool:
  Bytes.has_todo.go(1000000n, bs, False{})

# whether an item's bytes begin a `law ` declaration (after leading spaces/comments)
def Bytes.is_law(+bs: X.Bytes) -> Bool:
  X.Bytes.starts("law ", X.Cur.bs(X.Cur.skip(X.Cur.first(bs))))

def Decls.count(m: R.Memo, k: X.Bytes) -> Nat:
  List.length(&2, U32, Memo.ids(m, k))

def Hole.classify.if(is_todo: Bool, is_open_law: Bool) -> Maybe<&2, HoleKind>:
  match is_todo is_open_law:
    case True{} _:
      Some{HoleKind.todo{}}
    case False{} True{}:
      Some{HoleKind.law{}}
    case False{} False{}:
      None{}

def Hole.classify(+m: R.Memo, +name: X.Bytes, +bs: X.Bytes) -> Maybe<&2, HoleKind>:
  Hole.classify.if(Bytes.has_todo(bs), Bool.and(Bytes.is_law(bs), Nat.is_le(Decls.count(m, name), 1n)))

def Hole.gt(a: Hole, b: Hole) -> Bool:
  match a b:
    case Hole{_, _, _, _, +r1, c1} Hole{_, _, _, _, +r2, c2}:
      Bool.or(U32.is_gt(r1, r2), Bool.and(U32.is_eq(r1, r2), U32.is_gt(c1, c2)))

def Scans.add_non_base(is_base: Bool, n: U32, i: U32, next: List<&2, U32>) -> List<&2, U32>:
  match is_base:
    case True{}:
      next
    case False{}:
      R.Range(U32.to_nat(n), i, next)

def Scans.non_base_ids(fs: List<&2, R.Scan>, +i: U32) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{+path, _, _, +xs, _}, rest}:
      +n = U32.from_nat(List.length(&2, I.Item, xs))
      Scans.add_non_base(L.Path.is_base(path), n, i, Scans.non_base_ids(rest, U32.add(i, n)))

type HolesAcc is Data:
  HolesAcc{m: R.Memo, cache: Tr.Tree<Maybe<&2, X.Bytes>>, holes: List<&2, Hole>}

type ItemBytes is Data:
  ItemBytes{cache: Tr.Tree<Maybe<&2, X.Bytes>>, bs: X.Bytes}

def Item.bytes.scan(s: Maybe<&2, R.Scan>, +i: U32, first: U32, +texts: Nm.Trie<X.Pack>, cache: Tr.Tree<Maybe<&2, X.Bytes>>) -> ItemBytes:
  match s:
    case Some{R.Scan{path, _, _, xs, _}}:
      +c1 = R.Texts.of(None{}, i, first, xs, path, texts, cache)
      ItemBytes{c1, Maybe.default(&2, X.Bytes, Tr.Tree.get(~X.Bytes, c1, i), Nil{})}
    case None{}:
      ItemBytes{cache, Nil{}}

def Item.bytes.ref(r: Maybe<&2, R.Ref>, files: Tr.Tree<Maybe<&2, R.Scan>>, +i: U32, +texts: Nm.Trie<X.Pack>, cache: Tr.Tree<Maybe<&2, X.Bytes>>) -> ItemBytes:
  match r:
    case Some{R.Ref{f, _, _, first}}:
      Item.bytes.scan(Tr.Tree.get(~R.Scan, files, f), i, first, texts, cache)
    case None{}:
      ItemBytes{cache, Nil{}}

def Item.bytes.hit(hit: Maybe<&2, X.Bytes>, +m: R.Memo, +texts: Nm.Trie<X.Pack>, +i: U32, cache: Tr.Tree<Maybe<&2, X.Bytes>>) -> ItemBytes:
  match hit:
    case Some{bs}:
      ItemBytes{cache, bs}
    case None{}:
      Item.bytes.ref(R.Known.ref(Memo.known(m), i), Memo.files(m), i, texts, cache)

def Item.bytes(+m: R.Memo, +texts: Nm.Trie<X.Pack>, +i: U32, +cache: Tr.Tree<Maybe<&2, X.Bytes>>) -> ItemBytes:
  Item.bytes.hit(Tr.Tree.get(~X.Bytes, cache, i), m, texts, i, cache)

def Rev.count.if(has_preds: Bool, preds: Adj(), i: U32) -> U32:
  match has_preds:
    case True{}:
      Rev.count(preds, i)
    case False{}:
      0

def Holes.record.cone(f: Filled, kind: HoleKind, +i: U32, name: X.Bytes, path: X.Bytes, at: U32, c1: Tr.Tree<Maybe<&2, X.Bytes>>, holes: List<&2, Hole>, +preds: Adj(), +has_preds: Bool) -> HolesAcc:
  match f:
    case Filled{m1, cone_items, _}:
      +cdefs = U32s.len(cone_items, 0)
      +rev = Rev.count.if(has_preds, preds, i)
      HolesAcc{m1, c1, Con{Hole{name, path, at, kind, rev, cdefs}, holes}}

def Holes.record(hk: Maybe<&2, HoleKind>, +m: R.Memo, +texts: Nm.Trie<X.Pack>, +i: U32, name: X.Bytes, path: X.Bytes, at: U32, c1: Tr.Tree<Maybe<&2, X.Bytes>>, holes: List<&2, Hole>, +preds: Adj(), +has_preds: Bool) -> HolesAcc:
  match hk:
    case None{}:
      HolesAcc{m, c1, holes}
    case Some{kind}:
      Holes.record.cone(Memo.fill_ids(m, texts, [i]), kind, i, name, path, at, c1, holes, preds, has_preds)

def Holes.one.bytes(ib: ItemBytes, +i: U32, path: X.Bytes, at: U32, +ntab: Tr.Tree<Maybe<&2, X.Bytes>>, +texts: Nm.Trie<X.Pack>, +preds: Adj(), +has_preds: Bool, +m: R.Memo, holes: List<&2, Hole>) -> HolesAcc:
  match ib:
    case ItemBytes{c1, +bs}:
      +name = Item.name_at(ntab, i)
      Holes.record(Hole.classify(m, name, bs), m, texts, i, name, path, at, c1, holes, preds, has_preds)

def Holes.one(is_base: Bool, +i: U32, path: X.Bytes, at: U32, +ntab: Tr.Tree<Maybe<&2, X.Bytes>>, +texts: Nm.Trie<X.Pack>, +preds: Adj(), +has_preds: Bool, +m: R.Memo, cache: Tr.Tree<Maybe<&2, X.Bytes>>, holes: List<&2, Hole>) -> HolesAcc:
  match is_base:
    case True{}:
      HolesAcc{m, cache, holes}
    case False{}:
      Holes.one.bytes(Item.bytes(m, texts, i, cache), i, path, at, ntab, texts, preds, has_preds, m, holes)

def Holes.scan.loc(l: Loc, +i: U32, +ntab: Tr.Tree<Maybe<&2, X.Bytes>>, +texts: Nm.Trie<X.Pack>, +preds: Adj(), +has_preds: Bool, +m: R.Memo, cache: Tr.Tree<Maybe<&2, X.Bytes>>, holes: List<&2, Hole>) -> HolesAcc:
  match l:
    case Loc{+path, at, _}:
      Holes.one(L.Path.is_base(path), i, path, at, ntab, texts, preds, has_preds, m, cache, holes)

def Holes.scan(ids: List<&2, U32>, +ntab: Tr.Tree<Maybe<&2, X.Bytes>>, +texts: Nm.Trie<X.Pack>, +preds: Adj(), +has_preds: Bool, acc: HolesAcc) -> HolesAcc:
  match ids acc:
    case Nil{} acc:
      acc
    case Con{+i, rest} HolesAcc{+m, cache, holes}:
      Holes.scan(rest, ntab, texts, preds, has_preds, Holes.scan.loc(Item.pos(m, i), i, ntab, texts, preds, has_preds, m, cache, holes))

type HolesRes is Data:
  HolesRes{m: R.Memo, holes: List<&2, Hole>}

def Holes.done(a: HolesAcc) -> HolesRes:
  match a:
    case HolesAcc{m, _, holes}:
      HolesRes{m, So.Sort.by(~Hole, ~Hole.gt, List.reverse(&2, Hole, holes))}

def Reach.holes.dfs(d: Dfs, +m1: R.Memo, items: List<&2, U32>, texts: Nm.Trie<X.Pack>) -> HolesRes:
  match d:
    case Dfs{_, _, preds, _}:
      Holes.done(Holes.scan(items, Memo.name_tab(m1), texts, preds, True{}, HolesAcc{m1, Tr.Tree.none{}, Nil{}}))

def Reach.holes.filled(f: Filled, s: U32, texts: Nm.Trie<X.Pack>) -> HolesRes:
  match f:
    case Filled{+m1, items, _}:
      Reach.holes.dfs(Dfs.go(Graph.fuel(), Memo.edges(m1), [DfsFrame.enter{s}], Dfs{Tr.Tree.none{}, Nil{}, Tr.Tree.none{}, Tr.Tree.none{}}), m1, items, texts)

def Reach.holes.starts(starts: List<&2, U32>, +m: R.Memo, +texts: Nm.Trie<X.Pack>) -> HolesRes:
  match starts:
    case Nil{}:
      HolesRes{m, Nil{}}
    case Con{+s, rest}:
      Reach.holes.filled(Memo.fill_ids(m, texts, Con{s, rest}), s, texts)

# scan for ?TODOs and unfilled laws, either in root's reach or across all non-Base files
def Reach.holes(+m: R.Memo, +texts: Nm.Trie<X.Pack>, root: Maybe<&2, X.Bytes>) -> HolesRes:
  match root:
    case Some{+r}:
      Reach.holes.starts(Memo.ids(m, r), m, texts)
    case None{}:
      +ids = Scans.non_base_ids(Memo.scans(m), 0)
      Holes.done(Holes.scan(ids, Memo.name_tab(m), texts, Tr.Tree.none{}, False{}, HolesAcc{m, Tr.Tree.none{}, Nil{}}))
