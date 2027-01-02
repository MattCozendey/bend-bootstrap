import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../ones.bend as O
import ../shelf.bend as Sh
import ../solver.bend as V
import ../impl.bend as Cr
import ./solver_page.bend as P
import ../../../Shared/proofs/split.bend as By

# The work of the core does not look at the glances
# =================================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Marks() -> Data:
  Nm.Trie<Bool>

def Looks() -> Data:
  Nm.Trie<V.Glance>

def Qs() -> Data:
  List<&2, S.Question>

def bare(t: V.Tried) -> V.Tried:
  match t:
    case V.Tried{world, x, parts, ones, fails, runs, _}:
      V.Tried{world, x, parts, ones, fails, runs, Nm.Trie.empty{}}

def Bare.work(w: V.Work) -> V.Work:
  match w:
    case V.Work.idle{t}:
      V.Work.idle{bare(t)}
    case V.Work.run{t, r}:
      V.Work.run{bare(t), r}

def Bare(c: V.Compiled) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, over, t, more, turns}:
      V.Compiled{i, names, bad, whole, over, bare(t), more, turns}

def heard_bare(h: V.Heard, +j: V.Job, t: V.Tried) -> {V.Tried.heard(h, j, bare(t)) == bare(V.Tried.heard(h, j, t)) : V.Tried}:
  match h t:
    case V.Heard{Nil{}, True{}} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Heard{Nil{}, False{}} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Heard{Con{_, _}, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def x_bare(t: V.Tried) -> {V.Tried.x(bare(t)) == V.Tried.x(t) : Sh.Shelf}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def one_bare(+j: V.Job, +t: V.Tried) -> {V.Tried.ask(j, bare(t)) == bare(V.Tried.ask(j, t)) : V.Tried}:
  %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {V.Tried.told(V.Job.told(j, _), j, bare(t)) == bare(V.Tried.ask(j, t)) : V.Tried}
  {\{V.Told: +h => +xs => (%Equal.sym(V.Tried, V.Tried.heard(h, j, bare(t)), bare(V.Tried.heard(h, j, t)), heard_bare(h, j, t)) : {V.Tried.shown(xs, _) == bare(V.Tried.shown(xs, V.Tried.heard(h, j, t))) : V.Tried}; {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @t2: V.Tried -> {V.Tried.shown(xs, bare(t2)) == bare(V.Tried.shown(xs, t2)) : V.Tried}}(V.Tried.heard(h, j, t))); \{}} : @x2: V.Told -> {V.Tried.told(x2, j, bare(t)) == bare(V.Tried.told(x2, j, t)) : V.Tried}}(V.Job.told(j, V.Tried.x(t)))

def again_bare(j: V.Job, t: V.Tried) -> {V.Job.again(j, bare(t)) == V.Job.again(j, t) : V.Job}:
  match j t:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def run_bare(+j: V.Job, +t: V.Tried) -> {V.Tried.run(j, bare(t)) == bare(V.Tried.run(j, t)) : V.Tried}:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      By.bool(V.Names.few(ks, step, V.Part.ks(p)), few => {V.Tried.few(few, ks, j, bare(t)) == bare(V.Tried.few(few, ks, j, t)) : V.Tried}, (+t2 = V.Tried.small(ks, t); %Equal.sym(V.Tried, V.Tried.small(ks, bare(t)), bare(t2), {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @t3: V.Tried -> {V.Tried.small(ks, bare(t3)) == bare(V.Tried.small(ks, t3)) : V.Tried}}(t)) : {V.Tried.ask(V.Job.again(j, _), _) == bare(V.Tried.ask(V.Job.again(j, t2), t2)) : V.Tried}; %Equal.sym(V.Job, V.Job.again(j, bare(t2)), V.Job.again(j, t2), again_bare(j, t2)) : {V.Tried.ask(_, bare(t2)) == bare(V.Tried.ask(V.Job.again(j, t2), t2)) : V.Tried}; one_bare(V.Job.again(j, t2), t2)), (%Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {V.Tried.heard(V.Job.heard(j, _), j, bare(t)) == bare(V.Tried.heard(V.Job.heard(j, V.Tried.x(t)), j, t)) : V.Tried}; heard_bare(V.Job.heard(j, V.Tried.x(t)), j, t)))

def want_bare(ws: List<&2, V.Want>, +i: S.Instance, +over: Marks(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -g: Looks()) ->
  {V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, Nm.Trie.empty{}) == Bare.work(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, g)) : V.Work}:
  match ws:
    case Nil{}:
      {==}
    case Con{V.Want{+ks, +s}, +rest}:
      +step = Nat.max(s, V.Wants.step(rest))
      +all = {ws : List<&2, V.Want>}
      {\{V.Taken: _ => _ => {==}; \{}} : @x2: V.Taken -> {V.Work.taken(x2, world, x, parts, ones, fails, Nm.Trie.empty{}) == Bare.work(V.Work.taken(x2, world, x, parts, ones, fails, g)) : V.Work}}(V.Runs.best(runs, step, V.Job.pick(V.Job.of(V.Wants.names(all), step, i, x, parts, ones), u => V.Wants.plain(all, over), ks, step, i, x, parts, ones), Sl.Instance.open(i)))

def of_bare(t: V.Tried, +i: S.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool) -> {V.Work.of(bare(t), i, names, over, qs, again) == Bare.work(V.Work.of(t, i, names, over, qs, again)) : V.Work}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +g}:
      +open = Sl.Instance.open(i)
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, open, over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(again)), first => {V.Work.then(first, ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, open, over), i, over, world, x, parts, ones, fails, runs, Nm.Trie.empty{}) == Bare.work(V.Work.then(first, ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, open, over), i, over, world, x, parts, ones, fails, runs, g)) : V.Work}, want_bare(ws, i, over, world, x, parts, ones, fails, runs, g), want_bare(V.Wants.of(qs, names, True{}, x, parts, ones, fails, open, over), i, over, world, x, parts, ones, fails, runs, g))

def pay_run(+j: V.Job, +t: V.Tried, +i: S.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool) -> {V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again) == Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)) : V.Work}:
  %Equal.sym(V.Tried, V.Tried.run(j, bare(t)), bare(V.Tried.run(j, t)), run_bare(j, t)) : {V.Work.of(_, i, names, over, qs, again) == Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)) : V.Work}
  of_bare(V.Tried.run(j, t), i, names, over, qs, again)

# The core that stays is linear, so these see the work through the compiled instance that it leaves, and the core goes
# on the same on both sides

# the compiled instance that the work r leaves
def O(r: V.Worked & V.Stay, i: S.Instance, names: Marks(), over: Marks(), qs: Qs(), again: Bool, bad: List<&2, Sl.Hint>, whole: Bool, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32) -> V.Compiled:
  P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(r, i, names, bad, whole, over, more, turns, fuel)))

def kept_of_bare(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried) -> {V.Tried.kept.of(ds, bs, j, bare(t)) == bare(V.Tried.kept.of(ds, bs, j, t)) : V.Tried}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +g}:
      {\{V.Heard: \{Nil: _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{Con: _ => _ => _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{}} : @h2: V.Heard -> @t2: V.Tried -> {V.Tried.kept.heard(h2, j, bare(t2)) == bare(V.Tried.kept.heard(h2, j, t2)) : V.Tried}}(V.Heard.of(ds, bs, 0n, Nil{}, True{}), V.Tried{world, x, parts, V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j)), ones), fails, runs, g})

def ran_go(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: S.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, ih: @w: V.Work -> @st: V.Stay -> {O(V.Work.go(m, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}) ->
  {O(V.Work.paid(V.Work.ran(V.Job.ran(stays, j, bare(t), st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      {\{True: (%Equal.sym(V.Job, V.Job.again(j, bare(t)), V.Job.again(j, t), again_bare(j, t)) : {O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(_, V.Tried.x(bare(t)), at, c), _, bare(t), at), i, names, over, qs, again), w2 => st4 => V.Work.go(m, w2, i, names, over, qs, again, st4)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w2 => st4 => V.Work.go(m, w2, i, names, over, qs, again, st4)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), _, at, c), V.Job.again(j, t), bare(t), at), i, names, over, qs, again), w2 => st4 => V.Work.go(m, w2, i, names, over, qs, again, st4)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w2 => st4 => V.Work.go(m, w2, i, names, over, qs, again, st4)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; {\{Tuple: +bs => c2 => (st2 = {V.Stay.kept{c2, at} : V.Stay}; +u = V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), t); %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {O(V.Work.go(m, V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), _), bs, V.Job.again(j, t), bare(t)), i, names, over, qs, again), i, names, over, qs, again, st2), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, st2), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; %Equal.sym(V.Tried, V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), bare(t)), bare(u), kept_of_bare(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), t)) : {O(V.Work.go(m, V.Work.of(_, i, names, over, qs, again), i, names, over, qs, again, st2), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, st2), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; %Equal.sym(V.Work, V.Work.of(bare(u), i, names, over, qs, again), Bare.work(V.Work.of(u, i, names, over, qs, again)), of_bare(u, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, st2), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, st2), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; ih(V.Work.of(u, i, names, over, qs, again), st2)); \{}} : @r2: List<&2, Word(8n)> & Cr.Core -> {O(V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), bare(t), at), i, names, over, qs, again), w3 => st3 => V.Work.go(m, w3, i, names, over, qs, again, st3)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), t, at), i, names, over, qs, again), w3 => st3 => V.Work.go(m, w3, i, names, over, qs, again, st3)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}}(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c))); \{False: (%Equal.sym(V.Work, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), pay_run(j, t, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, V.Stay.kept{c, at}), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.kept{c, at}), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.kept{c, at})); \{}}} : @held2: Bool -> {O(V.Work.paid(V.Work.ran(V.Job.held(held2, j, bare(t), c, at), i, names, over, qs, again), w4 => st5 => V.Work.go(m, w4, i, names, over, qs, again, st5)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Job.held(held2, j, t, c, at), i, names, over, qs, again), w4 => st5 => V.Work.go(m, w4, i, names, over, qs, again, st5)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}}(V.Names.held(V.Job.asked(j), at))
    case True{} V.Stay.none{}:
      %Equal.sym(V.Work, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), pay_run(j, t, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st)
    case False{} st:
      %Equal.sym(V.Work, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), pay_run(j, t, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st)

def pay_go(r: V.Run, +t: V.Tried, st: V.Stay, +m: Nat, +i: S.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, ih: @w: V.Work -> @st: V.Stay -> {O(V.Work.go(m, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}) -> {O(V.Work.paid(V.Work.pay(r, bare(t), i, names, over, qs, again, st), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.pay(r, t, i, names, over, qs, again, st), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match r:
    case V.Run{+j, 0n}:
      ran_go(V.Job.stays(j), j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case V.Run{+j, 1n+0n}:
      ran_go(V.Job.stays(j), j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case V.Run{+j, 1n+(1n+left)}:
      ih(V.Work.run{t, V.Run{j, 1n+left}}, st)

def go_bare(+n: Nat, w: V.Work, +i: S.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, st: V.Stay) -> {O(V.Work.go(n, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(n, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match n w:
    case 0n V.Work.idle{_}:
      {==}
    case 1n+_ V.Work.idle{_}:
      {==}
    case 0n V.Work.run{t, r}:
      Equal.cong(V.Tried, V.Compiled, z => V.Compiled{i, names, bad, whole, over, z, more, turns}, V.Tried.wait(bare(t), r), bare(V.Tried.wait(t, r)), {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @t2: V.Tried -> {V.Tried.wait(bare(t2), r) == bare(V.Tried.wait(t2, r)) : V.Tried}}(t))
    case 1n+m V.Work.run{+t, +r}:
      pay_go(r, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, +w => st => go_bare(m, w, i, names, over, qs, again, bad, whole, more, turns, fuel, st))

# the compiled instance after the work of the core for a page. st: the core that stays
def Worked(c: V.Compiled, +fuel: U32, qs: Qs(), again: Bool, st: V.Stay) -> V.Compiled:
  P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Compiled.work(c, fuel, qs, again, st)))

def work_bare(c: V.Compiled, +fuel: U32, +qs: Qs(), +again: Bool, st: V.Stay) -> {Worked(Bare(c), fuel, qs, again, st) == Bare(Worked(c, fuel, qs, again, st)) : V.Compiled}:
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      {\{Zero: {==}; \{Succ: m => (%Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {O(V.Work.go(1n+m, V.Work.of(bare(t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(u => V.Instance.fits(i, names, bad), st, _, u2 => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(u => V.Instance.fits(i, names, bad), st, V.Tried.x(t), u2 => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; %Equal.sym(V.Work, V.Work.of(bare(t), i, names, over, qs, again), Bare.work(V.Work.of(t, i, names, over, qs, again)), of_bare(t, i, names, over, qs, again)) : {O(V.Work.go(1n+m, _, i, names, over, qs, again, V.Stay.or(u => V.Instance.fits(i, names, bad), st, V.Tried.x(t), u2 => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(u => V.Instance.fits(i, names, bad), st, V.Tried.x(t), u2 => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}; go_bare(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, V.Stay.or(u => V.Instance.fits(i, names, bad), st, V.Tried.x(t), u2 => V.Asks.names(qs, names)))); \{}}} : @n2: Nat -> {O(V.Work.all(n2, bare(t), i, names, over, qs, again, u => V.Instance.fits(i, names, bad), st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.all(n2, t, i, names, over, qs, again, u => V.Instance.fits(i, names, bad), st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}}(U32.to_nat(fuel))

def glance_bare(m: Nat, qs: Qs(), +t: V.Tried, +open: Names(), +names: Marks(), +bad: List<&2, Sl.Hint>, +near: Maybe<&2, List<&2, V.Near>>) -> {bare(V.Tried.glance(m, qs, t, open, names, bad, near)) == bare(t) : V.Tried}:
  match m qs:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+m Con{+q, rest}:
      +t2 = V.Ask.glance(V.Question.ask(q, names), t, open, names, bad, near)
      Equal.trans(V.Tried, bare(V.Tried.glance(m, rest, t2, open, names, bad, near)), bare(t2), bare(t), glance_bare(m, rest, t2, open, names, bad, near), {\{V.Ask.goals: +ks => By.bool(Bool.or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks)), seen => {bare(V.Tried.glance.new(seen, t, open, names, bad, near, ks)) == bare(t) : V.Tried}, {==}, (+c = V.Nears.part(near, ks, V.Tried.x(t)); {\{True: \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{False: \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}} : @told2: Bool -> @t22: V.Tried -> {bare(V.Tried.glance.put(told2, u => V.Glance.told(t, open, names, bad, ks, c), t22, ks)) == bare(t22) : V.Tried}}(V.Fails.told(V.Tried.fails(t), ks, c, open), t))); \{V.Ask.bad: _ => {==}; \{V.Ask.open: _ => _ => {==}; \{}}}} : @a2: V.Ask -> {bare(V.Ask.glance(a2, t, open, names, bad, near)) == bare(t) : V.Tried}}(V.Question.ask(q, names)))

def look_bare(c: V.Compiled, +m: Nat, +qs: Qs()) -> {Bare(V.Compiled.glance(c, m, qs)) == Bare(c) : V.Compiled}:
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      Equal.cong(V.Tried, V.Compiled, z => V.Compiled{i, names, bad, whole, over, z, more, turns}, bare(V.Tried.glance.if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), names, bad)), bare(t),
        By.bool(V.Fails.any(V.Tried.fails(t)), any => {bare(V.Tried.glance.if(any, m, qs, t, Sl.Instance.open(i), names, bad)) == bare(t) : V.Tried}, glance_bare(m, qs, t, Sl.Instance.open(i), names, bad, V.Tried.near(m, qs, t, Sl.Instance.open(i), names, bad)), {==}))
