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
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/split.bend as By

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

def again(j: V.Job, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {V.Job.again(j, V.Tried{world, x, parts, ones, fails, runs, g}) == V.Job.again(j, V.Tried{world, x, parts, ones, fails, runs, k}) : V.Job}:
  match j:
    case V.Job{_, _, _, _, _, _}:
      {==}

# The work
# --------

# the work that n units of w give, with no looks. st: the core that stays. It is linear, so the lemmas below take two
# works at once, and split st once for both
def Go(n: Nat, w: V.Work, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool, st: V.Stay) -> V.Worked:
  Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.go(n, w, i, names, over, qs, again, st)))

def heard(h: V.Heard, -j: V.Job, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {bare(V.Tried.heard(h, j, V.Tried{world, x, parts, ones, fails, runs, g})) == bare(V.Tried.heard(h, j, V.Tried{world, x, parts, ones, fails, runs, k})) : V.Tried}:
  match h:
    case V.Heard{Nil{}, True{}}:
      {==}
    case V.Heard{Nil{}, False{}}:
      {==}
    case V.Heard{Con{_, _}, _}:
      {==}

def Of(t: V.Tried, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Work:
  Work.bare(V.Work.of(t, i, names, over, qs, again))

# a step that does not read the looks keeps two worlds that differ in the looks only so
def via(-f: V.Tried -> V.Tried, +t: V.Tried, +u: V.Tried, e: {bare(t) == bare(u) : V.Tried}, ft: {bare(f(t)) == bare(f(bare(t))) : V.Tried}, fu: {bare(f(u)) == bare(f(bare(u))) : V.Tried}) -> {bare(f(t)) == bare(f(u)) : V.Tried}:
  %Equal.sym(V.Tried, bare(f(u)), bare(f(bare(u))), fu) : {bare(f(t)) == _ : V.Tried}
  %e : {bare(f(t)) == bare(f(_)) : V.Tried}
  ft

def x_bare(t: V.Tried) -> {V.Tried.x(bare(t)) == V.Tried.x(t) : Sh.Shelf}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def x_same(+t: V.Tried, +u: V.Tried, e: {bare(t) == bare(u) : V.Tried}) -> {V.Tried.x(t) == V.Tried.x(u) : Sh.Shelf}:
  %x_bare(t) : {_ == V.Tried.x(u) : Sh.Shelf}
  %x_bare(u) : {V.Tried.x(bare(t)) == _ : Sh.Shelf}
  %e : {V.Tried.x(bare(t)) == V.Tried.x(_) : Sh.Shelf}
  {==}

def kept_b(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried) -> {bare(V.Tried.kept.of(ds, bs, j, t)) == bare(V.Tried.kept.of(ds, bs, j, bare(t))) : V.Tried}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +g}:
      {\{V.Heard: \{Nil: _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{Con: _ => _ => _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{}} : @h2: V.Heard -> @t2: V.Tried -> {bare(V.Tried.kept.heard(h2, j, t2)) == bare(V.Tried.kept.heard(h2, j, bare(t2))) : V.Tried}}(V.Heard.of(ds, bs, 0n, Nil{}, True{}), V.Tried{world, x, parts, V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j)), ones), fails, runs, g})

def again_b(j: V.Job, t: V.Tried) -> {V.Job.again(j, t) == V.Job.again(j, bare(t)) : V.Job}:
  match j t:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def want(ws: List<&2, V.Want>, +i: S.Instance, +over: Nm.Trie<Bool>, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: Runs(), -g: Nm.Trie<V.Glance>, -k: Nm.Trie<V.Glance>) ->
  {Work.bare(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, g)) == Work.bare(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, k)) : V.Work}:
  match ws:
    case Nil{}:
      {==}
    case Con{V.Want{+ks, +step}, +rest}:
      +all : List<&2, V.Want> = ws
      +n = Nat.max(step, V.Wants.step(rest))
      {\{V.Taken: _ => _ => {==}; \{}} : @y2: V.Taken -> {Work.bare(V.Work.taken(y2, world, x, parts, ones, fails, g)) == Work.bare(V.Work.taken(y2, world, x, parts, ones, fails, k)) : V.Work}}(V.Runs.best(runs, n, V.Job.pick(V.Job.of(V.Wants.names(all), n, i, x, parts, ones), u => V.Wants.plain(all, over), ks, n, i, x, parts, ones), Sl.Instance.open(i)))

def of_bare(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> {Work.bare(V.Work.of(t, i, names, over, qs, again)) == Work.bare(V.Work.of(bare(t), i, names, over, qs, again)) : V.Work}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances}:
      +t1 = V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(again)), first => {Work.bare(V.Work.then(first, ws, u => t1, i, over, world, x, parts, ones, fails, runs, glances)) == Work.bare(V.Work.then(first, ws, u => t1, i, over, world, x, parts, ones, fails, runs, Nm.Trie.empty{})) : V.Work}, want(ws, i, over, world, x, parts, ones, fails, runs, glances, Nm.Trie.empty{}), want(t1, i, over, world, x, parts, ones, fails, runs, glances, Nm.Trie.empty{}))

def run_bare(+j: V.Job, t: V.Tried) -> {bare(V.Tried.run(j, t)) == bare(V.Tried.run(j, bare(t))) : V.Tried}:
  match j t:
    case V.Job{+asked, +p, +old, +step, +choices, +fit} V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      By.bool(V.Names.few(ks, step, V.Part.ks(p)), b => {bare(V.Tried.few(b, ks, j, V.Tried{world, x, parts, ones, fails, runs, glances})) == bare(V.Tried.few(b, ks, j, V.Tried{world, x, parts, ones, fails, runs, Nm.Trie.empty{}})) : V.Tried}, (+ds = Q.Shelf.names(x, ks); +o = V.Ones.part(ds, True{}, x, V.Ones.part(ds, False{}, x, ones)); +t3: V.Tried = V.Tried{world, x, parts, o, fails, runs, glances}; +t1: V.Tried = V.Tried{world, x, parts, o, fails, runs, Nm.Trie.empty{}}; +j2 = V.Job.again(j, t1); %Equal.sym(V.Job, V.Job.again(j, t3), j2, again(j, world, x, parts, o, fails, runs, glances, Nm.Trie.empty{})) : {bare(V.Tried.ask(_, t3)) == bare(V.Tried.ask(j2, t1)) : V.Tried}; {\{V.Told: +h => xs => {\{V.Tried: w => x3 => p3 => o3 => f => r => _ => \{V.Tried: w2 => x2 => p2 => o2 => f2 => r2 => _ => e2 => (%e2 : {bare(V.Tried.shown(xs, V.Tried{w, x3, p3, o3, f, r, Nm.Trie.empty{}})) == bare(V.Tried.shown(xs, _)) : V.Tried}; {==}); \{}}; \{}} : @t2: V.Tried -> @u2: V.Tried -> @e2: {bare(t2) == bare(u2) : V.Tried} -> {bare(V.Tried.shown(xs, t2)) == bare(V.Tried.shown(xs, u2)) : V.Tried}}(V.Tried.heard(h, j2, t3), V.Tried.heard(h, j2, t1), heard(h, j2, world, x, parts, o, fails, runs, glances, Nm.Trie.empty{})); \{}} : @y3: V.Told -> {bare(V.Tried.told(y3, j2, t3)) == bare(V.Tried.told(y3, j2, t1)) : V.Tried}}(V.Job.told(j2, x))), heard(V.Job.heard(j, x), j, world, x, parts, ones, fails, runs, glances, Nm.Trie.empty{}))

# two worlds that differ in the looks only want the same
def of_same(+t: V.Tried, +u: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, e: {bare(t) == bare(u) : V.Tried}) -> {Of(t, i, names, over, qs, again) == Of(u, i, names, over, qs, again) : V.Work}:
  -t1 = Of(u, i, names, over, qs, again)
  Equal.trans(V.Work, Of(t, i, names, over, qs, again), Of(bare(t), i, names, over, qs, again), t1, of_bare(t, i, names, over, qs, again),
    (%Equal.sym(V.Tried, bare(t), bare(u), e) : {Of(_, i, names, over, qs, again) == t1 : V.Work};
     Equal.sym(V.Work, t1, Of(bare(u), i, names, over, qs, again), of_bare(u, i, names, over, qs, again))))

def ran_same(stays: Bool, +j: V.Job, +t: V.Tried, +u: V.Tried, st: V.Stay, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +e: {bare(t) == bare(u) : V.Tried}, ih: @w: V.Work -> @v: V.Work -> @st: V.Stay -> @h: {Work.bare(w) == Work.bare(v) : V.Work} -> {Go(m, w, i, names, over, qs, again, st) == Go(m, v, i, names, over, qs, again, st) : V.Worked}) ->
  {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, u, st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)))) : V.Worked}:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      {\{True: (%Equal.trans(V.Job, V.Job.again(j, t), V.Job.again(j, bare(t)), V.Job.again(j, u), again_b(j, t), (%Equal.sym(V.Job, V.Job.again(j, u), V.Job.again(j, bare(u)), again_b(j, u)) : {V.Job.again(j, bare(t)) == _ : V.Job}; %e : {V.Job.again(j, bare(t)) == V.Job.again(j, _) : V.Job}; {==})) : {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w2 => st2 => V.Work.go(m, w2, i, names, over, qs, again, st2)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(_, V.Tried.x(u), at, c), _, u, at), i, names, over, qs, again), w2 => st2 => V.Work.go(m, w2, i, names, over, qs, again, st2)))) : V.Worked}; %x_same(t, u, e) : {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w2 => st2 => V.Work.go(m, w2, i, names, over, qs, again, st2)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), _, at, c), V.Job.again(j, t), u, at), i, names, over, qs, again), w2 => st2 => V.Work.go(m, w2, i, names, over, qs, again, st2)))) : V.Worked}; {\{Tuple: +bs => c2 => (+ds = V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)); %x_same(t, u, e) : {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.go(m, V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.kept{c2, at}))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.go(m, V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), _), bs, V.Job.again(j, t), u), i, names, over, qs, again), i, names, over, qs, again, V.Stay.kept{c2, at}))) : V.Worked}; ih(V.Work.of(V.Tried.kept.of(ds, bs, V.Job.again(j, t), t), i, names, over, qs, again), V.Work.of(V.Tried.kept.of(ds, bs, V.Job.again(j, t), u), i, names, over, qs, again), V.Stay.kept{c2, at}, of_same(V.Tried.kept.of(ds, bs, V.Job.again(j, t), t), V.Tried.kept.of(ds, bs, V.Job.again(j, t), u), i, names, over, qs, again, via(z3 => V.Tried.kept.of(ds, bs, V.Job.again(j, t), z3), t, u, e, kept_b(ds, bs, V.Job.again(j, t), t), kept_b(ds, bs, V.Job.again(j, t), u))))); \{}} : @r2: List<&2, Word(8n)> & Cr.Core -> {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), t, at), i, names, over, qs, again), w3 => st3 => V.Work.go(m, w3, i, names, over, qs, again, st3)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), u, at), i, names, over, qs, again), w3 => st3 => V.Work.go(m, w3, i, names, over, qs, again, st3)))) : V.Worked}}(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c))); \{False: ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Work.of(V.Tried.run(j, u), i, names, over, qs, again), V.Stay.kept{c, at}, of_same(V.Tried.run(j, t), V.Tried.run(j, u), i, names, over, qs, again, via(z4 => V.Tried.run(j, z4), t, u, e, run_bare(j, t), run_bare(j, u)))); \{}}} : @held2: Bool -> {Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.held(held2, j, t, c, at), i, names, over, qs, again), w4 => st4 => V.Work.go(m, w4, i, names, over, qs, again, st4)))) == Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.held(held2, j, u, c, at), i, names, over, qs, again), w4 => st4 => V.Work.go(m, w4, i, names, over, qs, again, st4)))) : V.Worked}}(V.Names.held(V.Job.asked(j), at))
    case True{} V.Stay.none{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Work.of(V.Tried.run(j, u), i, names, over, qs, again), st, of_same(V.Tried.run(j, t), V.Tried.run(j, u), i, names, over, qs, again, via(z => V.Tried.run(j, z), t, u, e, run_bare(j, t), run_bare(j, u))))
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

# two works that differ in the looks only do the same work
def go_same(+n: Nat, w: V.Work, v: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, +h: {Work.bare(w) == Work.bare(v) : V.Work}) -> {Go(n, w, i, names, over, qs, again, st) == Go(n, v, i, names, over, qs, again, st) : V.Worked}:
  match n w v:
    case n V.Work.idle{+t} V.Work.idle{+u}:
      %h : {V.Worked{n, G.Work.t(V.Work.idle{bare(t)})} == V.Worked{n, G.Work.t(_)} : V.Worked}
      {==}
    case n V.Work.idle{+t} V.Work.run{+u, +q}:
      K.ff({Go(n, V.Work.idle{t}, i, names, over, qs, again, st) == Go(n, V.Work.run{u, q}, i, names, over, qs, again, st) : V.Worked}, (%h : {Is.run(V.Work.idle{bare(t)}) == Is.run(_) : Bool}; {==}))
    case n V.Work.run{+t, +r} V.Work.idle{+u}:
      K.ff({Go(n, V.Work.run{t, r}, i, names, over, qs, again, st) == Go(n, V.Work.idle{u}, i, names, over, qs, again, st) : V.Worked}, Equal.sym(Bool, True{}, False{}, (%h : {Is.run(V.Work.run{bare(t), r}) == Is.run(_) : Bool}; {==})))
    case 0n V.Work.run{+t, +r} V.Work.run{+u, +q}:
      +e = {Equal.cong(V.Work, V.Tried, z => G.Work.t(z), V.Work.run{bare(t), r}, V.Work.run{bare(u), q}, h) : {bare(t) == bare(u) : V.Tried}}
      %h : {V.Worked{0n, bare(V.Tried.wait(t, r))} == V.Worked{0n, bare(V.Tried.wait(u, Run.of(_, r)))} : V.Worked}
      %via(z => V.Tried.wait(z, r), t, u, e, wait_b(t, r), wait_b(u, r)) : {V.Worked{0n, bare(V.Tried.wait(t, r))} == V.Worked{0n, _} : V.Worked}
      {==}
    case 1n+m V.Work.run{+t, +r} V.Work.run{+u, +q}:
      +e = {Equal.cong(V.Work, V.Tried, z => G.Work.t(z), V.Work.run{bare(t), r}, V.Work.run{bare(u), q}, h) : {bare(t) == bare(u) : V.Tried}}
      %h : {Go(1n+m, V.Work.run{t, r}, i, names, over, qs, again, st) == Go(1n+m, V.Work.run{u, Run.of(_, r)}, i, names, over, qs, again, st) : V.Worked}
      step(m, t, u, r, i, names, over, qs, again, st, e, w => v => st => h => go_same(m, w, v, i, names, over, qs, again, st, h))

def All(n: Nat, t: V.Tried, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool, fits: Unit -> Bool, st: V.Stay) -> V.Worked:
  Worked.bare(Pair.fst(V.Worked, V.Stay, V.Work.all(n, t, i, names, over, qs, again, fits, st)))

def all_same(n: Nat, +t: V.Tried, +u: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay, +e: {bare(t) == bare(u) : V.Tried}) -> {All(n, t, i, names, over, qs, again, fits, st) == All(n, u, i, names, over, qs, again, fits, st) : V.Worked}:
  match n:
    case 0n:
      %e : {V.Worked{0n, bare(t)} == V.Worked{0n, _} : V.Worked}
      {==}
    case 1n+(+n):
      +t1 = V.Asks.names(qs, names)
      %x_same(t, u, e) : {Go(1n+n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), z => t1)) == Go(1n+n, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, _, z => t1)) : V.Worked}
      go_same(1n+n, V.Work.of(t, i, names, over, qs, again), V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), z => t1), of_same(t, u, i, names, over, qs, again, e))
