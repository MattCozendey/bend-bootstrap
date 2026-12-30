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
import ./ctx.bend as Ctx

# The work of the core does not look at the glances
# =================================================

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

def Bare.worked(w: V.Worked) -> V.Worked:
  match w:
    case V.Worked{n, t}:
      V.Worked{n, bare(t)}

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

def shown_bare(-xs: List<&2, V.Shown>, t: V.Tried) -> {V.Tried.shown(xs, bare(t)) == bare(V.Tried.shown(xs, t)) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def told_bare(x: V.Told, +j: V.Job, +t: V.Tried) -> {V.Tried.told(x, j, bare(t)) == bare(V.Tried.told(x, j, t)) : V.Tried}:
  match x:
    case V.Told{+h, +xs}:
      %Equal.sym(V.Tried, V.Tried.heard(h, j, bare(t)), bare(V.Tried.heard(h, j, t)), heard_bare(h, j, t)) : {V.Tried.shown(xs, _) == bare(V.Tried.shown(xs, V.Tried.heard(h, j, t))) : V.Tried}
      shown_bare(xs, V.Tried.heard(h, j, t))

def one_bare(+j: V.Job, +t: V.Tried) -> {V.Tried.ask(j, bare(t)) == bare(V.Tried.ask(j, t)) : V.Tried}:
  %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {V.Tried.told(V.Job.told(j, _), j, bare(t)) == bare(V.Tried.ask(j, t)) : V.Tried}
  told_bare(V.Job.told(j, V.Tried.x(t)), j, t)

def small_bare(-ks: List<&2, List<&2, Word(8n)>>, t: V.Tried) -> {V.Tried.small(ks, bare(t)) == bare(V.Tried.small(ks, t)) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def again_bare(j: V.Job, t: V.Tried) -> {V.Job.again(j, bare(t)) == V.Job.again(j, t) : V.Job}:
  match j t:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def few_bare(few: Bool, +ks: List<&2, List<&2, Word(8n)>>, +j: V.Job, +t: V.Tried) -> {V.Tried.few(few, ks, j, bare(t)) == bare(V.Tried.few(few, ks, j, t)) : V.Tried}:
  match few:
    case True{}:
      +t2 = V.Tried.small(ks, t)
      %Equal.sym(V.Tried, V.Tried.small(ks, bare(t)), bare(t2), small_bare(ks, t)) : {V.Tried.ask(V.Job.again(j, _), _) == bare(V.Tried.ask(V.Job.again(j, t2), t2)) : V.Tried}
      %Equal.sym(V.Job, V.Job.again(j, bare(t2)), V.Job.again(j, t2), again_bare(j, t2)) : {V.Tried.ask(_, bare(t2)) == bare(V.Tried.ask(V.Job.again(j, t2), t2)) : V.Tried}
      one_bare(V.Job.again(j, t2), t2)
    case False{}:
      %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {V.Tried.heard(V.Job.heard(j, _), j, bare(t)) == bare(V.Tried.heard(V.Job.heard(j, V.Tried.x(t)), j, t)) : V.Tried}
      heard_bare(V.Job.heard(j, V.Tried.x(t)), j, t)

def job_bare(j: V.Job, +t: V.Tried) -> {V.Job.run(j, bare(t)) == bare(V.Job.run(j, t)) : V.Tried}:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few_bare(V.Names.few(ks, step, V.Part.ks(p)), ks, V.Job{asked, p, old, step, choices, fit}, t)

def run_bare(+j: V.Job, +t: V.Tried) -> {V.Tried.run(j, bare(t)) == bare(V.Tried.run(j, t)) : V.Tried}:
  job_bare(j, t)

def taken_bare(x: V.Taken, -world: List<&2, Bk.Term>, -at: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -g: Looks()) -> {V.Work.taken(x, world, at, parts, ones, fails, Nm.Trie.empty{}) == Bare.work(V.Work.taken(x, world, at, parts, ones, fails, g)) : V.Work}:
  match x:
    case V.Taken{_, _}:
      {==}

def want_bare(ws: List<&2, V.Want>, +i: S.Instance, +over: Ctx.Marks(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -g: Looks()) ->
  {V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, Nm.Trie.empty{}) == Bare.work(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, g)) : V.Work}:
  match ws:
    case Nil{}:
      {==}
    case Con{V.Want{+ks, +s}, +rest}:
      +step = Nat.max(s, V.Wants.step(rest))
      +all = {Con{V.Want{ks, s}, rest} : List<&2, V.Want>}
      taken_bare(V.Runs.best(runs, step, V.Job.pick(V.Job.of(V.Wants.names(all), step, i, x, parts, ones), u => V.Wants.plain(all, over), ks, step, i, x, parts, ones), Sl.Instance.open(i)), world, x, parts, ones, fails, g)

def then_bare(first: Bool, +ws: List<&2, V.Want>, +more: List<&2, V.Want>, +i: S.Instance, +over: Ctx.Marks(), +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -g: Looks()) ->
  {V.Work.then(first, ws, u => more, i, over, world, x, parts, ones, fails, runs, Nm.Trie.empty{}) == Bare.work(V.Work.then(first, ws, u => more, i, over, world, x, parts, ones, fails, runs, g)) : V.Work}:
  match first:
    case True{}:
      want_bare(ws, i, over, world, x, parts, ones, fails, runs, g)
    case False{}:
      want_bare(more, i, over, world, x, parts, ones, fails, runs, g)

def of_bare(t: V.Tried, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool) -> {V.Work.of(bare(t), i, names, over, qs, again) == Bare.work(V.Work.of(t, i, names, over, qs, again)) : V.Work}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +g}:
      +open = Sl.Instance.open(i)
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, open, over)
      then_bare(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, V.Wants.of(qs, names, True{}, x, parts, ones, fails, open, over), i, over, world, x, parts, ones, fails, runs, g)

def pay_run(+j: V.Job, +t: V.Tried, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool) -> {V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again) == Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)) : V.Work}:
  %Equal.sym(V.Tried, V.Tried.run(j, bare(t)), bare(V.Tried.run(j, t)), run_bare(j, t)) : {V.Work.of(_, i, names, over, qs, again) == Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)) : V.Work}
  of_bare(V.Tried.run(j, t), i, names, over, qs, again)

# The core that stays is linear, so these see the work through the compiled instance that it leaves, and the core goes
# on the same on both sides

# the compiled instance that the work r leaves
def O(r: V.Worked & V.Stay, i: S.Instance, names: Ctx.Marks(), over: Ctx.Marks(), qs: Qs(), again: Bool, bad: List<&2, Sl.Hint>, whole: Bool, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32) -> V.Compiled:
  P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Paid.of(r, i, names, bad, whole, over, more, turns, fuel)))

def kept_heard_bare(h: V.Heard, +j: V.Job, t: V.Tried) -> {V.Tried.kept.heard(h, j, bare(t)) == bare(V.Tried.kept.heard(h, j, t)) : V.Tried}:
  match h t:
    case V.Heard{Nil{}, _} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case V.Heard{Con{_, _}, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def kept_of_bare(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried) -> {V.Tried.kept.of(ds, bs, j, bare(t)) == bare(V.Tried.kept.of(ds, bs, j, t)) : V.Tried}:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +g}:
      kept_heard_bare(V.Heard.of(ds, bs, 0n, Nil{}, True{}), j, V.Tried{world, x, parts, V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j)), ones), fails, runs, g})

def kept_go(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +m: Nat, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, ih: @w: V.Work -> @st: V.Stay -> {O(V.Work.go(m, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}) ->
  {O(V.Work.paid(V.Work.ran(V.Tried.kept(r, j, bare(t), at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match r:
    case (+bs, c):
      st = {V.Stay.kept{c, at} : V.Stay}
      +u = V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t)
      %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {O(V.Work.go(m, V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), _), bs, j, bare(t)), i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      %Equal.sym(V.Tried, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, bare(t)), bare(u), kept_of_bare(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t)) : {O(V.Work.go(m, V.Work.of(_, i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      %Equal.sym(V.Work, V.Work.of(bare(u), i, names, over, qs, again), Bare.work(V.Work.of(u, i, names, over, qs, again)), of_bare(u, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(u, i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      ih(V.Work.of(u, i, names, over, qs, again), st)

# the run in the core that stays, when it has the names, or a new one
def held_go(held: Bool, +j: V.Job, +t: V.Tried, c: Cr.Core, +at: Nm.Trie<U32>, +m: Nat, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, ih: @w: V.Work -> @st: V.Stay -> {O(V.Work.go(m, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}) ->
  {O(V.Work.paid(V.Work.ran(V.Job.held(held, j, bare(t), c, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Job.held(held, j, t, c, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match held:
    case True{}:
        %Equal.sym(V.Job, V.Job.again(j, bare(t)), V.Job.again(j, t), again_bare(j, t)) : {O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(_, V.Tried.x(bare(t)), at, c), _, bare(t), at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
        %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), _, at, c), V.Job.again(j, t), bare(t), at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Tried.kept(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
        kept_go(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case False{}:
        %Equal.sym(V.Work, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), pay_run(j, t, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, V.Stay.kept{c, at}), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.kept{c, at}), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
        ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.kept{c, at})

def ran_go(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, ih: @w: V.Work -> @st: V.Stay -> {O(V.Work.go(m, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}) ->
  {O(V.Work.paid(V.Work.ran(V.Job.ran(stays, j, bare(t), st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      held_go(V.Names.held(V.Job.asked(j), at), j, t, c, at, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case True{} V.Stay.none{}:
      %Equal.sym(V.Work, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), pay_run(j, t, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, V.Stay.none{}), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.none{}), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.none{})
    case False{} st:
      %Equal.sym(V.Work, V.Work.of(V.Tried.run(j, bare(t)), i, names, over, qs, again), Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), pay_run(j, t, i, names, over, qs, again)) : {O(V.Work.go(m, _, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st)

def pay_go(r: V.Run, +t: V.Tried, st: V.Stay, +m: Nat, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, ih: @w: V.Work -> @st: V.Stay -> {O(V.Work.go(m, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(m, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}) -> {O(V.Work.paid(V.Work.pay(r, bare(t), i, names, over, qs, again, st), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.paid(V.Work.pay(r, t, i, names, over, qs, again, st), w => st => V.Work.go(m, w, i, names, over, qs, again, st)), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match r:
    case V.Run{+j, 0n}:
      ran_go(V.Job.stays(j), j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case V.Run{+j, 1n+0n}:
      ran_go(V.Job.stays(j), j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case V.Run{+j, 1n+(1n+left)}:
      ih(V.Work.run{t, V.Run{j, 1n+left}}, st)

def wait_bare(t: V.Tried, -r: V.Run) -> {V.Tried.wait(bare(t), r) == bare(V.Tried.wait(t, r)) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def go_bare(+n: Nat, w: V.Work, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, st: V.Stay) -> {O(V.Work.go(n, Bare.work(w), i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(n, w, i, names, over, qs, again, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match n w:
    case 0n V.Work.idle{_}:
      {==}
    case 1n+_ V.Work.idle{_}:
      {==}
    case 0n V.Work.run{t, r}:
      Equal.cong(V.Tried, V.Compiled, z => V.Compiled{i, names, bad, whole, over, z, more, turns}, V.Tried.wait(bare(t), r), bare(V.Tried.wait(t, r)), wait_bare(t, r))
    case 1n+m V.Work.run{+t, +r}:
      pay_go(r, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, +w => st => go_bare(m, w, i, names, over, qs, again, bad, whole, more, turns, fuel, st))

def all_bare(n: Nat, +t: V.Tried, +i: S.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, fits: Unit -> Bool, st: V.Stay) -> {O(V.Work.all(n, bare(t), i, names, over, qs, again, fits, st), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.all(n, t, i, names, over, qs, again, fits, st), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      %Equal.sym(Sh.Shelf, V.Tried.x(bare(t)), V.Tried.x(t), x_bare(t)) : {O(V.Work.go(1n+m, V.Work.of(bare(t), i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, _, u => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      %Equal.sym(V.Work, V.Work.of(bare(t), i, names, over, qs, again), Bare.work(V.Work.of(t, i, names, over, qs, again)), of_bare(t, i, names, over, qs, again)) : {O(V.Work.go(1n+m, _, i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel) == Bare(O(V.Work.go(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names))), i, names, over, qs, again, bad, whole, more, turns, fuel)) : V.Compiled}
      go_bare(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names)))

# the compiled instance after the work of the core for a page. st: the core that stays
def Worked(c: V.Compiled, +fuel: U32, qs: Qs(), again: Bool, st: V.Stay) -> V.Compiled:
  P.Paid.c(Pair.fst(V.Paid, V.Stay, V.Compiled.work(c, fuel, qs, again, st)))

def work_bare(c: V.Compiled, +fuel: U32, +qs: Qs(), +again: Bool, st: V.Stay) -> {Worked(Bare(c), fuel, qs, again, st) == Bare(Worked(c, fuel, qs, again, st)) : V.Compiled}:
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      all_bare(U32.to_nat(fuel), t, i, names, over, qs, again, bad, whole, more, turns, fuel, u => V.Instance.fits(i, names, bad), st)

# A look changes the glances only
# -------------------------------

def put_bare(told: Bool, -k: Unit -> V.Glance, t: V.Tried, -ks: Ctx.Names()) -> {bare(V.Tried.glance.put(told, k, t, ks)) == bare(t) : V.Tried}:
  match told t:
    case True{} V.Tried{_, _, _, _, _, _, _}:
      {==}
    case False{} V.Tried{_, _, _, _, _, _, _}:
      {==}

def new_bare(seen: Bool, +t: V.Tried, +open: Ctx.Names(), -names: Ctx.Marks(), -bad: List<&2, Sl.Hint>, +near: Maybe<&2, List<&2, V.Near>>, +ks: Ctx.Names()) -> {bare(V.Tried.glance.new(seen, t, open, names, bad, near, ks)) == bare(t) : V.Tried}:
  match seen:
    case True{}:
      {==}
    case False{}:
      +c = V.Nears.part(near, ks, V.Tried.x(t))
      put_bare(V.Fails.told(V.Tried.fails(t), ks, c, open), u => V.Glance.told(t, open, names, bad, ks, c), t, ks)

def ask_bare(a: V.Ask, +t: V.Tried, +open: Ctx.Names(), -names: Ctx.Marks(), -bad: List<&2, Sl.Hint>, +near: Maybe<&2, List<&2, V.Near>>) -> {bare(V.Ask.glance(a, t, open, names, bad, near)) == bare(t) : V.Tried}:
  match a:
    case V.Ask.goals{+ks}:
      new_bare(Bool.or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks)), t, open, names, bad, near, ks)
    case V.Ask.bad{_}:
      {==}
    case V.Ask.open{_, _}:
      {==}

def glance_bare(m: Nat, qs: Qs(), +t: V.Tried, +open: Ctx.Names(), +names: Ctx.Marks(), +bad: List<&2, Sl.Hint>, +near: Maybe<&2, List<&2, V.Near>>) -> {bare(V.Tried.glance(m, qs, t, open, names, bad, near)) == bare(t) : V.Tried}:
  match m qs:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+m Con{+q, rest}:
      +t2 = V.Ask.glance(V.Question.ask(q, names), t, open, names, bad, near)
      Equal.trans(V.Tried, bare(V.Tried.glance(m, rest, t2, open, names, bad, near)), bare(t2), bare(t), glance_bare(m, rest, t2, open, names, bad, near), ask_bare(V.Question.ask(q, names), t, open, names, bad, near))

def if_bare(any: Bool, +m: Nat, +qs: Qs(), +t: V.Tried, +open: Ctx.Names(), +names: Ctx.Marks(), +bad: List<&2, Sl.Hint>) -> {bare(V.Tried.glance.if(any, m, qs, t, open, names, bad)) == bare(t) : V.Tried}:
  match any:
    case True{}:
      glance_bare(m, qs, t, open, names, bad, V.Tried.near(m, qs, t, open, names, bad))
    case False{}:
      {==}

def look_bare(c: V.Compiled, m: Nat, qs: Qs()) -> {Bare(V.Compiled.glance(c, m, qs)) == Bare(c) : V.Compiled}:
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      Equal.cong(V.Tried, V.Compiled, z => V.Compiled{i, names, bad, whole, over, z, more, turns}, bare(V.Tried.glance.if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), names, bad)), bare(t),
        if_bare(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), names, bad))
