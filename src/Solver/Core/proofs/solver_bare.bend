import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../shelf.bend as Sh
import ../ones.bend as O
import ../small.bend as Q
import ./solver_grow.bend as G
import ../impl.bend as Cr
import ../../../Compiler/shared/wasm/kit.bend as K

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
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      then(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances, Nm.Trie.empty{})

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
      +ds = Q.Shelf.names(x, ks)
      +o = V.Ones.part(ds, True{}, x, V.Ones.part(ds, False{}, x, ones))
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

# the work that n units of w give, with no looks. st: the core that stays. It is linear, so the lemmas below take two
# works at once, and split st once for both
def Go(n: Nat, w: V.Work, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool, st: V.Stay) -> V.Worked:
  Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.go(n, w, i, names, over, qs, again, st)))

def Of(t: V.Tried, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Work:
  Work.bare(V.Work.of(t, i, names, over, qs, again))

# two worlds that differ in the looks only want the same
def of_same(+t: V.Tried, +u: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, e: {bare(t) == bare(u) : V.Tried}) -> {Of(t, i, names, over, qs, again) == Of(u, i, names, over, qs, again) : V.Work}:
  Equal.trans(V.Work, Of(t, i, names, over, qs, again), Of(bare(t), i, names, over, qs, again), Of(u, i, names, over, qs, again), of_bare(t, i, names, over, qs, again),
    (%Equal.sym(V.Tried, bare(t), bare(u), e) : {Of(_, i, names, over, qs, again) == Of(u, i, names, over, qs, again) : V.Work};
     Equal.sym(V.Work, Of(u, i, names, over, qs, again), Of(bare(u), i, names, over, qs, again), of_bare(u, i, names, over, qs, again))))

# a step that does not read the looks keeps two worlds that differ in the looks only so
def via(-f: V.Tried -> V.Tried, +t: V.Tried, +u: V.Tried, e: {bare(t) == bare(u) : V.Tried}, ft: {bare(f(t)) == bare(f(bare(t))) : V.Tried}, fu: {bare(f(u)) == bare(f(bare(u))) : V.Tried}) -> {bare(f(t)) == bare(f(u)) : V.Tried}:
  Equal.trans(V.Tried, bare(f(t)), bare(f(bare(t))), bare(f(u)), ft,
    Equal.trans(V.Tried, bare(f(bare(t))), bare(f(bare(u))), bare(f(u)), Equal.cong(V.Tried, V.Tried, z => bare(f(z)), bare(t), bare(u), e), Equal.sym(V.Tried, bare(f(u)), bare(f(bare(u))), fu)))

def x_bare(t: V.Tried) -> {V.Tried.x(bare(t)) == V.Tried.x(t) : Sh.Shelf}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def x_same(+t: V.Tried, +u: V.Tried, e: {bare(t) == bare(u) : V.Tried}) -> {V.Tried.x(t) == V.Tried.x(u) : Sh.Shelf}:
  Equal.trans(Sh.Shelf, V.Tried.x(t), V.Tried.x(bare(t)), V.Tried.x(u), Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)),
    Equal.trans(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(bare(u)), V.Tried.x(u), Equal.cong(V.Tried, Sh.Shelf, z => V.Tried.x(z), bare(t), bare(u), e), x_bare(u)))

def heard_b(h: V.Heard, -j: V.Job, t: V.Tried) -> {bare(V.Tried.heard(h, j, t)) == bare(V.Tried.heard(h, j, bare(t))) : V.Tried}:
  match h t:
    case V.Heard{Nil{}, True{}} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Heard{Nil{}, False{}} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Heard{Con{_, _}, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def wait_b(t: V.Tried, -r: V.Run) -> {bare(V.Tried.wait(t, r)) == bare(V.Tried.wait(bare(t), r)) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def Is.run(w: V.Work) -> Bool:
  match w:
    case V.Work.idle{_}:
      False{}
    case V.Work.run{_, _}:
      True{}

def Run.of(w: V.Work, d: V.Run) -> V.Run:
  match w:
    case V.Work.idle{_}:
      d
    case V.Work.run{_, r}:
      r

def kept_heard_b(h: V.Heard, -j: V.Job, t: V.Tried) -> {bare(V.Tried.kept.heard(h, j, t)) == bare(V.Tried.kept.heard(h, j, bare(t))) : V.Tried}:
  match h t:
    case V.Heard{Nil{}, _} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Heard{Con{_, _}, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def kept_b(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried) -> {bare(V.Tried.kept.of(ds, bs, j, t)) == bare(V.Tried.kept.of(ds, bs, j, bare(t))) : V.Tried}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +g}:
      kept_heard_b(V.Heard.of(ds, bs, 0n, Nil{}, True{}), j, V.Tried{world, x, parts, V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j)), ones), fails, runs, g})

def kept_same(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +u: V.Tried, +at: Nm.Trie<U32>, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +e: {bare(t) == bare(u) : V.Tried}, ih: @w: V.Work -> @v: V.Work -> @st: V.Stay -> @h: {Work.bare(w) == Work.bare(v) : V.Work} -> {Go(m, w, i, names, over, qs, again, st) == Go(m, v, i, names, over, qs, again, st) : V.Worked}) ->
  {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r, j, u, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) : V.Worked}:
  match r:
    case (+bs, c):
      +ds = V.Kept.book(V.Job.asked(j), V.Tried.x(t))
      %x_same(t, u, e) : {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.go(m, V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.kept{c, at}))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.go(m, V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), _), bs, j, u), i, names, over, qs, again), i, names, over, qs, again, V.Stay.kept{c, at}))) : V.Worked}
      ih(V.Work.of(V.Tried.kept.of(ds, bs, j, t), i, names, over, qs, again), V.Work.of(V.Tried.kept.of(ds, bs, j, u), i, names, over, qs, again), V.Stay.kept{c, at},
        of_same(V.Tried.kept.of(ds, bs, j, t), V.Tried.kept.of(ds, bs, j, u), i, names, over, qs, again, via(z => V.Tried.kept.of(ds, bs, j, z), t, u, e, kept_b(ds, bs, j, t), kept_b(ds, bs, j, u))))

def again_b(j: V.Job, t: V.Tried) -> {V.Job.again(j, t) == V.Job.again(j, bare(t)) : V.Job}:
  match j t:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def again_same(+j: V.Job, +t: V.Tried, +u: V.Tried, +e: {bare(t) == bare(u) : V.Tried}) -> {V.Job.again(j, t) == V.Job.again(j, u) : V.Job}:
  Equal.trans(V.Job, V.Job.again(j, t), V.Job.again(j, bare(t)), V.Job.again(j, u), again_b(j, t),
    Equal.trans(V.Job, V.Job.again(j, bare(t)), V.Job.again(j, bare(u)), V.Job.again(j, u), Equal.cong(V.Tried, V.Job, z => V.Job.again(j, z), bare(t), bare(u), e), Equal.sym(V.Job, V.Job.again(j, u), V.Job.again(j, bare(u)), again_b(j, u))))

# the run in the core that stays, when it has the names, or a new one
def held_same(held: Bool, +j: V.Job, +t: V.Tried, +u: V.Tried, c: Cr.Core, +at: Nm.Trie<U32>, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +e: {bare(t) == bare(u) : V.Tried}, ih: @w: V.Work -> @v: V.Work -> @st: V.Stay -> @h: {Work.bare(w) == Work.bare(v) : V.Work} -> {Go(m, w, i, names, over, qs, again, st) == Go(m, v, i, names, over, qs, again, st) : V.Worked}) ->
  {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.held(held, j, t, c, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.held(held, j, u, c, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) : V.Worked}:
  match held:
    case True{}:
        %again_same(j, t, u, e) : {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(_, V.Tried.x(u), at, c), _, u, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) : V.Worked}
        %x_same(t, u, e) : {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), _, at, c), V.Job.again(j, t), u, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) : V.Worked}
        kept_same(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, u, at, m, i, names, over, qs, again, e, ih)
    case False{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Work.of(V.Tried.run(j, u), i, names, over, qs, again), V.Stay.kept{c, at}, of_same(V.Tried.run(j, t), V.Tried.run(j, u), i, names, over, qs, again, via(z => V.Tried.run(j, z), t, u, e, run_bare(j, t), run_bare(j, u))))

def ran_same(stays: Bool, +j: V.Job, +t: V.Tried, +u: V.Tried, st: V.Stay, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +e: {bare(t) == bare(u) : V.Tried}, ih: @w: V.Work -> @v: V.Work -> @st: V.Stay -> @h: {Work.bare(w) == Work.bare(v) : V.Work} -> {Go(m, w, i, names, over, qs, again, st) == Go(m, v, i, names, over, qs, again, st) : V.Worked}) ->
  {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, u, st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) : V.Worked}:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      held_same(V.Names.held(V.Job.asked(j), at), j, t, u, c, at, m, i, names, over, qs, again, e, ih)
    case True{} V.Stay.none{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Work.of(V.Tried.run(j, u), i, names, over, qs, again), V.Stay.none{}, of_same(V.Tried.run(j, t), V.Tried.run(j, u), i, names, over, qs, again, via(z => V.Tried.run(j, z), t, u, e, run_bare(j, t), run_bare(j, u))))
    case False{} st:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Work.of(V.Tried.run(j, u), i, names, over, qs, again), st, of_same(V.Tried.run(j, t), V.Tried.run(j, u), i, names, over, qs, again, via(z => V.Tried.run(j, z), t, u, e, run_bare(j, t), run_bare(j, u))))

def step(+m: Nat, +t: V.Tried, +u: V.Tried, r: V.Run, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, +e: {bare(t) == bare(u) : V.Tried}, ih: @w: V.Work -> @v: V.Work -> @st: V.Stay -> @h: {Work.bare(w) == Work.bare(v) : V.Work} -> {Go(m, w, i, names, over, qs, again, st) == Go(m, v, i, names, over, qs, again, st) : V.Worked}) ->
  {Go(1n+m, V.Work.run{t, r}, i, names, over, qs, again, st) == Go(1n+m, V.Work.run{u, r}, i, names, over, qs, again, st) : V.Worked}:
  match r:
    case V.Run{+j, 0n}:
      ran_same(V.Job.stays(j), j, t, u, st, m, i, names, over, qs, again, e, ih)
    case V.Run{+j, 1n+0n}:
      ran_same(V.Job.stays(j), j, t, u, st, m, i, names, over, qs, again, e, ih)
    case V.Run{+j, 1n+(1n+(+l))}:
      ih(V.Work.run{t, V.Run{j, 1n+l}}, V.Work.run{u, V.Run{j, 1n+l}}, st, Equal.cong(V.Tried, V.Work, z => V.Work.run{z, V.Run{j, 1n+l}}, bare(t), bare(u), e))

# two works that differ in the looks only do the same work
def go_same(+n: Nat, w: V.Work, v: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, +h: {Work.bare(w) == Work.bare(v) : V.Work}) -> {Go(n, w, i, names, over, qs, again, st) == Go(n, v, i, names, over, qs, again, st) : V.Worked}:
  match n w v:
    case n V.Work.idle{+t} V.Work.idle{+u}:
      Equal.cong(V.Work, V.Worked, z => V.Worked{n, G.Work.t(z)}, V.Work.idle{bare(t)}, V.Work.idle{bare(u)}, h)
    case n V.Work.idle{+t} V.Work.run{+u, +q}:
      K.ff({Go(n, V.Work.idle{t}, i, names, over, qs, again, st) == Go(n, V.Work.run{u, q}, i, names, over, qs, again, st) : V.Worked}, Equal.cong(V.Work, Bool, z => Is.run(z), V.Work.idle{bare(t)}, V.Work.run{bare(u), q}, h))
    case n V.Work.run{+t, +r} V.Work.idle{+u}:
      K.ff({Go(n, V.Work.run{t, r}, i, names, over, qs, again, st) == Go(n, V.Work.idle{u}, i, names, over, qs, again, st) : V.Worked}, Equal.sym(Bool, True{}, False{}, Equal.cong(V.Work, Bool, z => Is.run(z), V.Work.run{bare(t), r}, V.Work.idle{bare(u)}, h)))
    case 0n V.Work.run{+t, +r} V.Work.run{+u, +q}:
      +e = {Equal.cong(V.Work, V.Tried, z => G.Work.t(z), V.Work.run{bare(t), r}, V.Work.run{bare(u), q}, h) : {bare(t) == bare(u) : V.Tried}}
      %Equal.cong(V.Work, V.Run, z => Run.of(z, r), V.Work.run{bare(t), r}, V.Work.run{bare(u), q}, h) : {V.Worked{0n, bare(V.Tried.wait(t, r))} == V.Worked{0n, bare(V.Tried.wait(u, _))} : V.Worked}
      Equal.cong(V.Tried, V.Worked, z => V.Worked{0n, z}, bare(V.Tried.wait(t, r)), bare(V.Tried.wait(u, r)), via(z => V.Tried.wait(z, r), t, u, e, wait_b(t, r), wait_b(u, r)))
    case 1n+m V.Work.run{+t, +r} V.Work.run{+u, +q}:
      +e = {Equal.cong(V.Work, V.Tried, z => G.Work.t(z), V.Work.run{bare(t), r}, V.Work.run{bare(u), q}, h) : {bare(t) == bare(u) : V.Tried}}
      %Equal.cong(V.Work, V.Run, z => Run.of(z, r), V.Work.run{bare(t), r}, V.Work.run{bare(u), q}, h) : {Go(1n+m, V.Work.run{t, r}, i, names, over, qs, again, st) == Go(1n+m, V.Work.run{u, _}, i, names, over, qs, again, st) : V.Worked}
      step(m, t, u, r, i, names, over, qs, again, st, e, +w => +v => st => h => go_same(m, w, v, i, names, over, qs, again, st, h))

def All(n: Nat, t: V.Tried, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool, fits: Unit -> Bool, st: V.Stay) -> V.Worked:
  Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.all(n, t, i, names, over, qs, again, fits, st)))

def all_same(n: Nat, +t: V.Tried, +u: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay, +e: {bare(t) == bare(u) : V.Tried}) -> {All(n, t, i, names, over, qs, again, fits, st) == All(n, u, i, names, over, qs, again, fits, st) : V.Worked}:
  match n:
    case 0n:
      Equal.cong(V.Tried, V.Worked, x => V.Worked{0n, x}, bare(t), bare(u), e)
    case 1n+(+n):
      %x_same(t, u, e) : {Go(1n+n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names(qs, names))) == Go(1n+n, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, _, z => V.Asks.names(qs, names))) : V.Worked}
      go_same(1n+n, V.Work.of(t, i, names, over, qs, again), V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names(qs, names)), of_same(t, u, i, names, over, qs, again, e))
