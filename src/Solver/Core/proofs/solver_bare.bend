import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../impl.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ../ones.bend as O
import ../small.bend as Q
import ./solver_grow.bend as G

# The looks that are kept
# =======================
#
# A page keeps looks at its questions. They change nothing of the work that comes after it. bare: with no look

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Runs() -> Data:
  List<&2, V.Run>

def bare(t: V.Tried) -> V.Tried:
  match t:
    case V.Tried{world, x, parts, ones, fails, runs, _}:
      V.Tried{world, x, parts, ones, fails, runs, Nm.Trie.empty{}}

def Work.bare(w: V.Work) -> V.Work:
  match w:
    case V.Work.idle{t}:
      V.Work.idle{bare(t)}
    case V.Work.run{t, r}:
      V.Work.run{bare(t), r}

def Worked.bare(x: V.Worked) -> V.Worked:
  match x:
    case V.Worked{n, t}:
      V.Worked{n, bare(t)}

def bare_twice(t: V.Tried) -> {bare(bare(t)) == bare(t) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

# What is wanted
# --------------

def taken(y: V.Taken, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {Work.bare(V.Work.taken(y, world, x, parts, ones, fails, g)) == Work.bare(V.Work.taken(y, world, x, parts, ones, fails, k)) : V.Work}:
  match y:
    case V.Taken{_, _}:
      {==}

def want(ws: List<&2, V.Want>, +i: S.Instance, +over: Nm.Trie<Bool>, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {Work.bare(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, g)) == Work.bare(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, k)) : V.Work}:
  match ws:
    case Nil{}:
      {==}
    case Con{V.Want{+ks, +step}, +rest}:
      +all : List<&2, V.Want> = Con{V.Want{ks, step}, rest}
      +n = Nat.max(step, V.Wants.step(rest))
      taken(V.Runs.best(runs, n, V.Job.pick(V.Job.of(V.Wants.names(all), n, i, x, parts, ones), u => V.Wants.plain(all, over), ks, n, i, x, parts, ones), Sl.Instance.open(i)), world, x, parts, ones, fails, g, k)

def then(first: Bool, ws: List<&2, V.Want>, more: Unit -> List<&2, V.Want>, +i: S.Instance, +over: Nm.Trie<Bool>, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {Work.bare(V.Work.then(first, ws, more, i, over, world, x, parts, ones, fails, runs, g)) == Work.bare(V.Work.then(first, ws, more, i, over, world, x, parts, ones, fails, runs, k)) : V.Work}:
  match first:
    case True{}:
      want(ws, i, over, world, x, parts, ones, fails, runs, g, k)
    case False{}:
      want(more(Unit{}), i, over, world, x, parts, ones, fails, runs, g, k)

def of_bare(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> {Work.bare(V.Work.of(t, i, names, over, qs, again)) == Work.bare(V.Work.of(bare(t), i, names, over, qs, again)) : V.Work}:
  match t:
    case V.Tried{world, +x, +parts, +ones, +fails, +runs, glances}:
      +ws = V.Wants.of(qs, names, False{}, x, parts, fails, Sl.Instance.open(i), over)
      then(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, u => V.Wants.of(qs, names, True{}, x, parts, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances, Nm.Trie.empty{})

# A run
# -----

def shown(-xs: List<&2, V.Shown>, t: V.Tried, u: V.Tried, e: {bare(t) == bare(u) : V.Tried}) -> {bare(V.Tried.shown(xs, t)) == bare(V.Tried.shown(xs, u)) : V.Tried}:
  match t u:
    case V.Tried{w, x, p, o, f, r, g} V.Tried{w2, x2, p2, o2, f2, r2, g2}:
      Equal.cong(V.Tried, V.Tried, y => bare(V.Tried.shown(xs, y)), V.Tried{w, x, p, o, f, r, Nm.Trie.empty{}}, V.Tried{w2, x2, p2, o2, f2, r2, Nm.Trie.empty{}}, e)

def heard(h: V.Heard, -j: V.Job, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {bare(V.Tried.heard(h, j, V.Tried{world, x, parts, ones, fails, runs, g})) == bare(V.Tried.heard(h, j, V.Tried{world, x, parts, ones, fails, runs, k})) : V.Tried}:
  match h:
    case V.Heard{Nil{}, True{}}:
      {==}
    case V.Heard{Nil{}, False{}}:
      {==}
    case V.Heard{Con{_, _}, _}:
      {==}

def told(y: V.Told, +j: V.Job, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: Runs(), +g: Nm.Trie<V.Glance>, +k: Nm.Trie<V.Glance>) ->
  {bare(V.Tried.told(y, j, V.Tried{world, x, parts, ones, fails, runs, g})) == bare(V.Tried.told(y, j, V.Tried{world, x, parts, ones, fails, runs, k})) : V.Tried}:
  match y:
    case V.Told{+h, xs}:
      shown(xs, V.Tried.heard(h, j, V.Tried{world, x, parts, ones, fails, runs, g}), V.Tried.heard(h, j, V.Tried{world, x, parts, ones, fails, runs, k}), heard(h, j, world, x, parts, ones, fails, runs, g, k))

def again(j: V.Job, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {V.Job.again(j, V.Tried{world, x, parts, ones, fails, runs, g}) == V.Job.again(j, V.Tried{world, x, parts, ones, fails, runs, k}) : V.Job}:
  match j:
    case V.Job{_, _, _, _, _, _}:
      {==}

def few(b: Bool, +ks: Names(), +j: V.Job, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: Runs(), +g: Nm.Trie<V.Glance>, +k: Nm.Trie<V.Glance>) ->
  {bare(V.Tried.few(b, ks, j, V.Tried{world, x, parts, ones, fails, runs, g})) == bare(V.Tried.few(b, ks, j, V.Tried{world, x, parts, ones, fails, runs, k})) : V.Tried}:
  match b:
    case True{}:
      +o = V.Ones.small(List.length(&2, List<&2, Word(8n)>, ks), Sl.Defs.names(Q.Shelf.names(x, ks)), x, ones)
      +j2 = V.Job.again(j, V.Tried{world, x, parts, o, fails, runs, k})
      %Equal.sym(V.Job, V.Job.again(j, V.Tried{world, x, parts, o, fails, runs, g}), j2, again(j, world, x, parts, o, fails, runs, g, k)) :
        {bare(V.Tried.ask(_, V.Tried{world, x, parts, o, fails, runs, g})) == bare(V.Tried.ask(j2, V.Tried{world, x, parts, o, fails, runs, k})) : V.Tried}
      told(V.Job.told(j2, x), j2, world, x, parts, o, fails, runs, g, k)
    case False{}:
      heard(V.Job.heard(j, x), j, world, x, parts, ones, fails, runs, g, k)

def run_bare(j: V.Job, t: V.Tried) -> {bare(V.Tried.run(j, t)) == bare(V.Tried.run(j, bare(t))) : V.Tried}:
  match j t:
    case V.Job{+asked, +p, +old, +step, +choices, +fit} V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few(V.Names.few(ks, step, V.Part.ks(p)), ks, V.Job{asked, p, old, step, choices, fit}, world, x, parts, ones, fails, runs, glances, Nm.Trie.empty{})

# The work
# --------

def Go(n: Nat, w: V.Work, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Worked:
  Worked.bare(V.Work.go(n, w, i, names, over, qs, again))

def Of(t: V.Tried, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Work:
  Work.bare(V.Work.of(t, i, names, over, qs, again))

# two worlds that differ in the looks only want the same
def of_same(+t: V.Tried, +u: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, e: {bare(t) == bare(u) : V.Tried}) -> {Of(t, i, names, over, qs, again) == Of(u, i, names, over, qs, again) : V.Work}:
  Equal.trans(V.Work, Of(t, i, names, over, qs, again), Of(bare(t), i, names, over, qs, again), Of(u, i, names, over, qs, again), of_bare(t, i, names, over, qs, again),
    (%Equal.sym(V.Tried, bare(t), bare(u), e) : {Of(_, i, names, over, qs, again) == Of(u, i, names, over, qs, again) : V.Work};
     Equal.sym(V.Work, Of(u, i, names, over, qs, again), Of(bare(u), i, names, over, qs, again), of_bare(u, i, names, over, qs, again))))

def ran(+t: V.Tried, +u: V.Tried, +n: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, e: {bare(t) == bare(u) : V.Tried},
  ga: {Go(n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again) == Go(n, Of(t, i, names, over, qs, again), i, names, over, qs, again) : V.Worked},
  gb: {Go(n, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again) == Go(n, Of(u, i, names, over, qs, again), i, names, over, qs, again) : V.Worked}) -> {Go(n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again) == Go(n, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again) : V.Worked}:
  +a = V.Work.of(t, i, names, over, qs, again)
  +b = V.Work.of(u, i, names, over, qs, again)
  Equal.trans(V.Worked, Go(n, a, i, names, over, qs, again), Go(n, Work.bare(a), i, names, over, qs, again), Go(n, b, i, names, over, qs, again), ga,
    (%Equal.sym(V.Work, Work.bare(a), Work.bare(b), of_same(t, u, i, names, over, qs, again, e)) : {Go(n, _, i, names, over, qs, again) == Go(n, b, i, names, over, qs, again) : V.Worked};
     Equal.sym(V.Worked, Go(n, b, i, names, over, qs, again), Go(n, Work.bare(b), i, names, over, qs, again), gb)))

def go_bare(n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> {Go(n, w, i, names, over, qs, again) == Go(n, Work.bare(w), i, names, over, qs, again) : V.Worked}:
  match n w:
    case 0n V.Work.idle{+t}:
      %Equal.sym(V.Tried, bare(bare(t)), bare(t), bare_twice(t)) : {V.Worked{0n, bare(t)} == V.Worked{0n, _} : V.Worked}
      {==}
    case 1n+(+n) V.Work.idle{+t}:
      %Equal.sym(V.Tried, bare(bare(t)), bare(t), bare_twice(t)) : {V.Worked{1n+n, bare(t)} == V.Worked{1n+n, _} : V.Worked}
      {==}
    case 0n V.Work.run{V.Tried{_, _, _, _, _, _, _}, _}:
      {==}
    case 1n+n V.Work.run{+t, V.Run{+j, 1n+(1n+(+l))}}:
      go_bare(n, V.Work.run{t, V.Run{j, 1n+l}}, i, names, over, qs, again)
    case 1n+(+n) V.Work.run{+t, V.Run{+j, 1n}}:
      ran(V.Tried.run(j, t), V.Tried.run(j, bare(t)), n, i, names, over, qs, again, run_bare(j, t), go_bare(n, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again), go_bare(n, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), i, names, over, qs, again))
    case 1n+(+n) V.Work.run{+t, V.Run{+j, 0n}}:
      ran(V.Tried.run(j, t), V.Tried.run(j, bare(t)), n, i, names, over, qs, again, run_bare(j, t), go_bare(n, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again), go_bare(n, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), i, names, over, qs, again))

def All(n: Nat, t: V.Tried, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Worked:
  Worked.bare(V.Work.all(n, t, i, names, over, qs, again))

def all_same(n: Nat, +t: V.Tried, +u: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, e: {bare(t) == bare(u) : V.Tried}) -> {All(n, t, i, names, over, qs, again) == All(n, u, i, names, over, qs, again) : V.Worked}:
  match n:
    case 0n:
      Equal.cong(V.Tried, V.Worked, x => V.Worked{0n, x}, bare(t), bare(u), e)
    case 1n+(+n):
      ran(t, u, 1n+n, i, names, over, qs, again, e, go_bare(1n+n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again), go_bare(1n+n, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again))
