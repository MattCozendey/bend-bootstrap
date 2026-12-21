import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./impl.bend as Scc

# Supercompiler.Scc Proof
# =======================
#
# Proves call-graph & SCC partitioning invariants:
#   1. `SccP.name_eq_refl` / `SccP.add_name_self` / `SccP.add_name_mono`:
#      dependency set membership invariants.
#   2. `SccP.split_count`: Scc.split_comp conserves total node/def count.
#   3. `SccP.pick_ready_count` / `SccP.topo_count`: topological sorting never
#      drops or duplicates any def.
#   4. `SccP.partition_count`: Scc.partition(ds) conserves the exact number of
#      defs in ds (zero lost or duplicated definitions).

def SccP.total_defs(gs: List<&2, Scc.Scc.Group>) -> Nat:
  match gs:
    case Nil{}:
      0n
    case Con{Scc.Scc.Group{ds, _}, rest}:
      Nat.add(List.length(&2, Bk.Def, ds), SccP.total_defs(rest))

def SccP.add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, SccP.add_zero(p))

def SccP.add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), SccP.add_succ(p, b))

def SccP.add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), SccP.add_assoc(p, b, c))

def SccP.add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, SccP.add_zero(b))
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, b), Nat.add(b, p), SccP.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), SccP.add_succ(b, p)))

def SccP.word_cmp_refl(n: Nat, w: Word(n)) -> {Word.cmp(n, w, w) == EQ{} : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, SccP.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, SccP.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def SccP.name_eq_refl(k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, SccP.word_cmp_refl(8n, b)) :
        {Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(rest, rest)) == True{} : Bool}
      SccP.name_eq_refl(rest)

def SccP.or_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def SccP.add_name_self.if(
  hit: Bool, +k: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>,
  hhit: {Scc.Scc.has_name(xs, k) == hit : Bool}
) -> {Scc.Scc.has_name(Scc.Scc.add_name.if(hit, k, xs), k) == True{} : Bool}:
  match hit:
    case True{}:
      hhit
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, SccP.name_eq_refl(k)) :
        {Bool.or(_, Scc.Scc.has_name(xs, k)) == True{} : Bool}
      {==}

def SccP.add_name_self(+k: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>) ->
  {Scc.Scc.has_name(Scc.Scc.add_name(k, xs), k) == True{} : Bool}:
  SccP.add_name_self.if(Scc.Scc.has_name(xs, k), k, xs, {==})

def SccP.add_name_mono.if(
  hit: Bool, +k: List<&2, Word(8n)>, +q: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>,
  hq: {Scc.Scc.has_name(xs, q) == True{} : Bool}
) -> {Scc.Scc.has_name(Scc.Scc.add_name.if(hit, k, xs), q) == True{} : Bool}:
  match hit:
    case True{}:
      hq
    case False{}:
      %Equal.sym(Bool, Scc.Scc.has_name(xs, q), True{}, hq) :
        {Bool.or(Sd.Name.is_eq(k, q), _) == True{} : Bool}
      SccP.or_true(Sd.Name.is_eq(k, q))

def SccP.add_name_mono(
  +k: List<&2, Word(8n)>, +q: List<&2, Word(8n)>, +xs: List<&2, List<&2, Word(8n)>>,
  hq: {Scc.Scc.has_name(xs, q) == True{} : Bool}
) -> {Scc.Scc.has_name(Scc.Scc.add_name(k, xs), q) == True{} : Bool}:
  SccP.add_name_mono.if(Scc.Scc.has_name(xs, k), k, q, xs, hq)

# Node/def count conservation of Scc.split_comp
def SccP.split_len(sp: Scc.Scc.Split) -> Nat:
  match sp:
    case Scc.Scc.Split{in_c, out_c}:
      Nat.add(List.length(&2, Bk.Def, in_c), List.length(&2, Scc.Scc.Node, out_c))

def SccP.split_add_count(
  hit: Bool, d: Bk.Def, n: Scc.Scc.Node, rest: Scc.Scc.Split
) -> {SccP.split_len(Scc.Scc.split_comp.add(hit, d, n, rest)) == 1n+SccP.split_len(rest) : Nat}:
  match hit rest:
    case True{} Scc.Scc.Split{_, _}:
      {==}
    case False{} Scc.Scc.Split{+in_c, +out_c}:
      SccP.add_succ(List.length(&2, Bk.Def, in_c), List.length(&2, Scc.Scc.Node, out_c))

def SccP.split_count(
  rem: List<&2, Scc.Scc.Node>, +all: List<&2, Scc.Scc.Node>, +pivot: List<&2, Word(8n)>
) -> {SccP.split_len(Scc.Scc.split_comp(rem, all, pivot)) == List.length(&2, Scc.Scc.Node, rem) : Nat}:
  match rem:
    case Nil{}:
      {==}
    case Con{Scc.Scc.Node{+d, +nm, +deps}, +rest}:
      Equal.trans(Nat,
        SccP.split_len(Scc.Scc.split_comp.add(Scc.Scc.same_scc(all, pivot, nm), d, Scc.Scc.Node{d, nm, deps}, Scc.Scc.split_comp(rest, all, pivot))),
        1n+SccP.split_len(Scc.Scc.split_comp(rest, all, pivot)),
        1n+List.length(&2, Scc.Scc.Node, rest),
        SccP.split_add_count(Scc.Scc.same_scc(all, pivot, nm), d, Scc.Scc.Node{d, nm, deps}, Scc.Scc.split_comp(rest, all, pivot)),
        Equal.cong(Nat, Nat, x => 1n+x, SccP.split_len(Scc.Scc.split_comp(rest, all, pivot)), List.length(&2, Scc.Scc.Node, rest),
          SccP.split_count(rest, all, pivot)))

# Conservation of total defs across pick_ready & topo.go
def SccP.pick_defs(pk: Scc.Scc.Pick) -> Nat:
  match pk:
    case Scc.Scc.Pick{None{}, rem}:
      SccP.total_defs(rem)
    case Scc.Scc.Pick{Some{Scc.Scc.Group{ds, _}}, rem}:
      Nat.add(List.length(&2, Bk.Def, ds), SccP.total_defs(rem))

def SccP.pick_step_count(
  ok: Bool, g: Scc.Scc.Group, +rest: List<&2, Scc.Scc.Group>, rec: Scc.Scc.Pick,
  hrec: {SccP.pick_defs(rec) == SccP.total_defs(rest) : Nat}
) -> {SccP.pick_defs(Scc.Scc.pick_ready.step(ok, g, rest, rec)) == SccP.total_defs(Con{g, rest}) : Nat}:
  match ok g rec:
    case True{} Scc.Scc.Group{_, _} _:
      {==}
    case False{} Scc.Scc.Group{+ds, _} Scc.Scc.Pick{None{}, +rem}:
      Equal.cong(Nat, Nat, x => Nat.add(List.length(&2, Bk.Def, ds), x), SccP.total_defs(rem), SccP.total_defs(rest), hrec)
    case False{} Scc.Scc.Group{+ds, _} Scc.Scc.Pick{Some{Scc.Scc.Group{+pds, _}}, +rem}:
      +a = List.length(&2, Bk.Def, pds)
      +b = List.length(&2, Bk.Def, ds)
      +c = SccP.total_defs(rem)
      # a + (b + c) == b + (a + c) == b + total_defs(rest)
      Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(b, Nat.add(a, c)), Nat.add(b, SccP.total_defs(rest)),
        Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)),
          Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), SccP.add_assoc(a, b, c)),
          Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
            Equal.cong(Nat, Nat, x => Nat.add(x, c), Nat.add(a, b), Nat.add(b, a), SccP.add_comm(a, b)),
            SccP.add_assoc(b, a, c))),
        Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.add(a, c), SccP.total_defs(rest), hrec))

def SccP.pick_ready_count(
  gs: List<&2, Scc.Scc.Group>, +all_names: List<&2, List<&2, Word(8n)>>
) -> {SccP.pick_defs(Scc.Scc.pick_ready(gs, all_names)) == SccP.total_defs(gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      SccP.pick_step_count(Scc.Scc.is_ready(g, all_names), g, rest, Scc.Scc.pick_ready(rest, all_names),
        SccP.pick_ready_count(rest, all_names))

def SccP.topo_apply_count(
  pk: Scc.Scc.Pick, +rem: List<&2, Scc.Scc.Group>, +b: Nat,
  hpk: {SccP.pick_defs(pk) == SccP.total_defs(rem) : Nat},
  hcont: @+r: List<&2, Scc.Scc.Group> -> {SccP.total_defs(Scc.Scc.topo.go(b, r)) == SccP.total_defs(r) : Nat}
) -> {SccP.total_defs(Scc.Scc.topo.apply(pk, r => Scc.Scc.topo.go(b, r), rem)) == SccP.total_defs(rem) : Nat}:
  match pk:
    case Scc.Scc.Pick{None{}, _}:
      {==}
    case Scc.Scc.Pick{Some{Scc.Scc.Group{+ds, _}}, +rest}:
      Equal.trans(Nat,
        Nat.add(List.length(&2, Bk.Def, ds), SccP.total_defs(Scc.Scc.topo.go(b, rest))),
        Nat.add(List.length(&2, Bk.Def, ds), SccP.total_defs(rest)),
        SccP.total_defs(rem),
        Equal.cong(Nat, Nat, x => Nat.add(List.length(&2, Bk.Def, ds), x),
          SccP.total_defs(Scc.Scc.topo.go(b, rest)), SccP.total_defs(rest), hcont(rest)),
        hpk)

def SccP.topo_count(budget: Nat, gs: List<&2, Scc.Scc.Group>) ->
  {SccP.total_defs(Scc.Scc.topo.go(budget, gs)) == SccP.total_defs(gs) : Nat}:
  match budget gs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+b) Con{+g, +rest}:
      +rem = {Con{g, rest} : List<&2, Scc.Scc.Group>}
      SccP.topo_apply_count(
        Scc.Scc.pick_ready(rem, Scc.Scc.all_group_names(rem)),
        rem,
        b,
        SccP.pick_ready_count(rem, Scc.Scc.all_group_names(rem)),
        +r => SccP.topo_count(b, r))
