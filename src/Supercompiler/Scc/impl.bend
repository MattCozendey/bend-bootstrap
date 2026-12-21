import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk

# Supercompiler.Scc
# =================
#
# Pure functional per-SCC call-graph partitioning and topological ordering
# over Bend2 Core books (List<&2, Bk.Def>).
#
# Given a book `ds`, computes:
#   - exact direct reference edges per def
#   - bounded transitive reachability
#   - strongly connected components ordered callees-first (leaf SCCs before
#     callers), with `is_rec = True` whenever any def in the SCC reaches itself.

type Scc.Node is Data:
  Scc.Node{def_item: Bk.Def, name: List<&2, Word(8n)>, deps: List<&2, List<&2, Word(8n)>>}

type Scc.Group is Data:
  Scc.Group{defs: List<&2, Bk.Def>, is_rec: Bool}

type Scc.Split is Data:
  Scc.Split{in_comp: List<&2, Bk.Def>, out_comp: List<&2, Scc.Node>}

type Scc.Pick is Data:
  Scc.Pick{chosen: Maybe<&2, Scc.Group>, rest: List<&2, Scc.Group>}

def Scc.has_name(xs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Sd.Name.is_eq(h, k) || Scc.has_name(t, k)

def Scc.add_name.if(hit: Bool, k: List<&2, Word(8n)>, xs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      xs
    case False{}:
      Con{k, xs}

def Scc.add_name(+k: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Scc.add_name.if(Scc.has_name(xs, k), k, xs)

def Scc.union(xs: List<&2, List<&2, Word(8n)>>, ys: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      Scc.union(t, Scc.add_name(h, ys))

def Scc.refs_of(t: Bk.Term, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Ref{k}:
      Scc.add_name(k, acc)
    case Bk.Term.Ann{x, _}:
      Scc.refs_of(x, acc)
    case Bk.Term.Let{_, v, f}:
      Scc.refs_of(f, Scc.refs_of(v, acc))
    case Bk.Term.Lam{_, f}:
      Scc.refs_of(f, acc)
    case Bk.Term.App{_, f, x}:
      Scc.refs_of(x, Scc.refs_of(f, acc))
    case Bk.Term.Tup{_, a, b}:
      Scc.refs_of(b, Scc.refs_of(a, acc))
    case Bk.Term.Prj{h}:
      Scc.refs_of(h, acc)
    case Bk.Term.Mat{_, h, m}:
      Scc.refs_of(m, Scc.refs_of(h, acc))
    case Bk.Term.Rwt{e, _, f}:
      Scc.refs_of(f, Scc.refs_of(e, acc))
    case Bk.Term.Min{a, b}:
      Scc.refs_of(b, Scc.refs_of(a, acc))
    case _:
      acc

def Scc.build_nodes(ds: List<&2, Bk.Def>) -> List<&2, Scc.Node>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{+k, T, +v, o}, rest}:
      Con{Scc.Node{Bk.Def{k, T, v, o}, k, Scc.refs_of(v, [])}, Scc.build_nodes(rest)}

def Scc.deps_of.if(hit: Bool, deps: List<&2, List<&2, Word(8n)>>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      deps
    case False{}:
      rest

def Scc.deps_of(nodes: List<&2, Scc.Node>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match nodes:
    case Nil{}:
      []
    case Con{Scc.Node{_, nm, deps}, rest}:
      Scc.deps_of.if(Sd.Name.is_eq(nm, k), deps, Scc.deps_of(rest, k))

def Scc.expand_frontier(frontier: List<&2, List<&2, Word(8n)>>, +nodes: List<&2, Scc.Node>, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match frontier:
    case Nil{}:
      acc
    case Con{k, rest}:
      Scc.expand_frontier(rest, nodes, Scc.union(Scc.deps_of(nodes, k), acc))

def Scc.reach.go(steps: Nat, +nodes: List<&2, Scc.Node>, +seen: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match steps:
    case 0n:
      seen
    case 1n+m:
      Scc.reach.go(m, nodes, Scc.expand_frontier(seen, nodes, seen))

# Nodes reachable in >= 1 step from `k`
def Scc.reach_plus(+nodes: List<&2, Scc.Node>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  +n = List.length(&2, Scc.Node, nodes)
  Scc.reach.go(n, nodes, Scc.deps_of(nodes, k))

def Scc.reaches(+nodes: List<&2, Scc.Node>, +src: List<&2, Word(8n)>, +dst: List<&2, Word(8n)>) -> Bool:
  Scc.has_name(Scc.reach_plus(nodes, src), dst)

def Scc.same_scc(+nodes: List<&2, Scc.Node>, +a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) -> Bool:
  Sd.Name.is_eq(a, b) || (Scc.reaches(nodes, a, b) && Scc.reaches(nodes, b, a))

def Scc.split_comp.add(hit: Bool, d: Bk.Def, n: Scc.Node, rest: Scc.Split) -> Scc.Split:
  match hit rest:
    case True{} Scc.Split{in_c, out_c}:
      Scc.Split{Con{d, in_c}, out_c}
    case False{} Scc.Split{in_c, out_c}:
      Scc.Split{in_c, Con{n, out_c}}

def Scc.split_comp(rem: List<&2, Scc.Node>, +all: List<&2, Scc.Node>, +pivot: List<&2, Word(8n)>) -> Scc.Split:
  match rem:
    case Nil{}:
      Scc.Split{[], []}
    case Con{Scc.Node{+d, +nm, deps}, rest}:
      Scc.split_comp.add(
        Scc.same_scc(all, pivot, nm),
        d,
        Scc.Node{d, nm, deps},
        Scc.split_comp(rest, all, pivot))

def Scc.is_group_rec(+all: List<&2, Scc.Node>, +pivot: List<&2, Word(8n)>, ds: List<&2, Bk.Def>) -> Bool:
  match ds:
    case Con{_, Con{_, _}}:
      True{}
    case _:
      Scc.reaches(all, pivot, pivot)

def Scc.split_in(sp: Scc.Split) -> List<&2, Bk.Def>:
  match sp:
    case Scc.Split{in_c, _}:
      in_c

def Scc.split_out(sp: Scc.Split) -> List<&2, Scc.Node>:
  match sp:
    case Scc.Split{_, out_c}:
      out_c

def Scc.partition.go(budget: Nat, +all: List<&2, Scc.Node>, rem: List<&2, Scc.Node>) -> List<&2, Scc.Group>:
  match budget rem:
    case 0n _:
      []
    case _ Nil{}:
      []
    case 1n+b Con{Scc.Node{d, +nm, deps}, rest}:
      +sp = Scc.split_comp(Con{Scc.Node{d, nm, deps}, rest}, all, nm)
      +comp = Scc.split_in(sp)
      +grp = {Scc.Group{comp, Scc.is_group_rec(all, nm, comp)} : Scc.Group}
      Con{grp, Scc.partition.go(b, all, Scc.split_out(sp))}

# Check whether any def in `g` has an external dependency still inside `others`
def Scc.group_names(ds: List<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      []
    case Con{Bk.Def{k, _, _, _}, rest}:
      Con{k, Scc.group_names(rest)}

def Scc.group_defs(g: Scc.Group) -> List<&2, Bk.Def>:
  match g:
    case Scc.Group{ds, _}:
      ds

def Scc.all_group_names(gs: List<&2, Scc.Group>) -> List<&2, List<&2, Word(8n)>>:
  match gs:
    case Nil{}:
      []
    case Con{g, rest}:
      Scc.union(Scc.group_names(Scc.group_defs(g)), Scc.all_group_names(rest))

def Scc.deps_of_defs(ds: List<&2, Bk.Def>, acc: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      acc
    case Con{Bk.Def{_, _, v, _}, rest}:
      Scc.deps_of_defs(rest, Scc.refs_of(v, acc))

def Scc.any_in(xs: List<&2, List<&2, Word(8n)>>, +set: List<&2, List<&2, Word(8n)>>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Scc.has_name(set, h) || Scc.any_in(t, set)

def Scc.filter_out.if(drop: Bool, h: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match drop:
    case True{}:
      rest
    case False{}:
      Con{h, rest}

def Scc.filter_out(xs: List<&2, List<&2, Word(8n)>>, +drop_set: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match xs:
    case Nil{}:
      []
    case Con{+h, t}:
      Scc.filter_out.if(Scc.has_name(drop_set, h), h, Scc.filter_out(t, drop_set))

def Scc.is_ready(g: Scc.Group, +other_names: List<&2, List<&2, Word(8n)>>) -> Bool:
  match g:
    case Scc.Group{+ds, _}:
      +own = Scc.group_names(ds)
      +ext = Scc.filter_out(Scc.deps_of_defs(ds, []), own)
      Bool.not(Scc.any_in(ext, other_names))

def Scc.pick_ready.step(
  ok: Bool,
  g: Scc.Group,
  rest: List<&2, Scc.Group>,
  rec: Scc.Pick
) -> Scc.Pick:
  match ok rec:
    case True{} _:
      Scc.Pick{Some{g}, rest}
    case False{} Scc.Pick{picked, rem}:
      Scc.Pick{picked, Con{g, rem}}

def Scc.pick_ready(gs: List<&2, Scc.Group>, +all_names: List<&2, List<&2, Word(8n)>>) -> Scc.Pick:
  match gs:
    case Nil{}:
      Scc.Pick{None{}, []}
    case Con{+g, +rest}:
      Scc.pick_ready.step(Scc.is_ready(g, all_names), g, rest, Scc.pick_ready(rest, all_names))

def Scc.topo.apply(pk: Scc.Pick, cont: List<&2, Scc.Group> -> List<&2, Scc.Group>, fallback: List<&2, Scc.Group>) -> List<&2, Scc.Group>:
  match pk:
    case Scc.Pick{Some{g}, rest}:
      Con{g, cont(rest)}
    case Scc.Pick{None{}, _}:
      fallback

def Scc.topo.go(budget: Nat, +gs: List<&2, Scc.Group>) -> List<&2, Scc.Group>:
  match budget gs:
    case 0n rem:
      rem
    case _ Nil{}:
      []
    case 1n+b rem:
      Scc.topo.apply(Scc.pick_ready(rem, Scc.all_group_names(rem)), r => Scc.topo.go(b, r), rem)

# Partition a book into SCCs in topological order (callees before callers)
def Scc.partition(ds: List<&2, Bk.Def>) -> List<&2, Scc.Group>:
  +nodes = Scc.build_nodes(ds)
  +n = List.length(&2, Scc.Node, nodes)
  +raw = Scc.partition.go(n, nodes, nodes)
  Scc.topo.go(List.length(&2, Scc.Group, raw), raw)
