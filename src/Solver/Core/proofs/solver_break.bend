import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../impl.bend as Cr
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../ones.bend as O
import ../rest.bend as Y
import ./solver_fuel.bend as Fu
import ./solver_grow.bend as G
import ./solver_work.bend as W
import ../../../Shared/proofs/num.bend as N
import ./solver_stay.bend as St
import ./solver_worked.bend as Wd
import ./solver_core.bend as Co
import ../../../Shared/proofs/split.bend as By

# The work of the core over a page break
# ======================================
#
# Work.all with a + b units leaves what it leaves with a units and then with b units. The run that is not paid whole
# waits, and the next page takes it again.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Runs() -> Data:
  List<&2, V.Run>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def and_l(a: Bool, -b: Bool, h: Is(Bool.and(a, b))) -> Is(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and_r(a: Bool, -b: Bool, h: Is(Bool.and(a, b))) -> Is(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(Is(b), h)

def both(a: Bool, -b: Bool, ha: Is(a), hb: Is(b)) -> Is(Bool.and(a, b)):
  match a:
    case True{}:
      hb
    case False{}:
      ha

# The run that is taken
# ---------------------

def Serves(r: V.Run, step: Nat, ks: Names(), c: V.Part, open: Names()) -> Data:
  Is(V.Run.serves(r, step, ks, c, open))

# it serves the names, and no other one that does has less left
type Least<-t: V.Taken, -step: Nat, -ks: Names(), -c: V.Part, -open: Names(), -new: V.Run> is Data:
  Least{r: V.Run, rest: Runs(), e: {t == V.Taken{r, rest} : V.Taken}, s: Serves(r, step, ks, c, open), m: Is(Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))))}

# what is not less has as much left, when it serves
def not_less(s: Bool, l: Bool, +x: Nat, +y: Nat, el: {Nat.is_le(x, y) == l : Bool}, h: {Bool.and(s, l) == False{} : Bool}, hs: Is(s)) -> Is(Nat.is_le(y, x)):
  match s l:
    case True{} True{}:
      K.ft(Is(Nat.is_le(y, x)), h)
    case True{} False{}:
      Fu.le.other(x, y, el)
    case False{} _:
      K.ff(Is(Nat.is_le(y, x)), hs)

def least(runs: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, hs: Serves(new, step, ks, c, open)) -> Least<V.Runs.take(runs, step, ks, c, open, new), step, ks, c, open, new>:
  match runs:
    case Nil{}:
      Least{new, runs, {==}, hs, K.le.refl(V.Run.left(new))}
    case Con{+x, +xs}:
      {\{Least: +r => +rest => +e => s => m => (%Equal.sym(V.Taken, V.Runs.take(xs, step, ks, c, open, new), V.Taken{r, rest}, e) : Least<V.Taken.if(V.Run.is_less(x, step, ks, c, open, V.Run.left(V.Taken.r(_))), x, xs, _), step, ks, c, open, new>; By.bool.of(V.Run.is_less(x, step, ks, c, open, V.Run.left(r)), l => Least<V.Taken.if(l, x, xs, V.Taken{r, rest}), step, ks, c, open, new>, +el => Least{x, xs, {==}, and_l(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), el), (%Equal.sym(V.Taken, V.Runs.take(xs, step, ks, c, open, new), V.Taken{r, rest}, e) : Is(Nat.is_le(V.Run.left(x), V.Run.left(V.Taken.r(_)))); and_r(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), el))}, +el => (+z = V.Runs.take(rest, step, ks, c, open, new); Least{r, Con{x, rest}, {==}, s, {\{True: z2 => hx2 => hz2 => hx2({==}); \{False: \{V.Taken: _ => _ => hx2 => hz2 => hz2; \{}}; \{}}} : @b2: Bool -> @+z3: V.Taken -> @hx2: (Is(b2) -> Is(Nat.is_le(V.Run.left(r), V.Run.left(x)))) -> @hz2: Is(Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(z3)))) -> Is(Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(V.Taken.if(b2, x, rest, z3)))))}(V.Run.is_less(x, step, ks, c, open, V.Run.left(V.Taken.r(z))), z, h2 => not_less(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), V.Run.left(x), V.Run.left(r), {==}, el, and_l(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(V.Taken.r(z))), h2)), m)}))); \{}} : @h3: Least<V.Runs.take(xs, step, ks, c, open, new), step, ks, c, open, new> -> Least<V.Runs.take(Con{x, xs}, step, ks, c, open, new), step, ks, c, open, new>}(least(xs, step, ks, c, open, new, hs))

# a new run serves its own names
def names_same(ks: Names()) -> Is(V.Names.same(ks, ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      both(Sd.Name.is_eq(k, k), V.Names.same(rest, rest), Np.name.refl(k), names_same(rest))

def Job.step(j: V.Job) -> Nat:
  match j:
    case V.Job{_, _, _, step, _, _}:
      step

def own(+step: Nat, +asked: Names(), +p: V.Part, +old: V.Part, +b: Nat, +choices: List<&2, Sl.Choice>, +fit: Bool, +open: Names(), eb: {b == step : Nat}) -> Serves(V.Run.of(V.Job{asked, p, old, b, choices, fit}), step, asked, p, open):
  +on = Bool.or(Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit})), V.Names.same(asked, asked))
  both(Nat.is_le(step, b), Bool.and(V.Job.serves(V.Job{asked, p, old, b, choices, fit}, asked, p, open), on),
    (%Equal.sym(Nat, b, step, eb) : Is(Nat.is_le(step, _)); K.le.refl(step)),
    both(V.Job.serves(V.Job{asked, p, old, b, choices, fit}, asked, p, open), on,
      (%Equal.sym(Bool, V.Names.same(asked, asked), True{}, names_same(asked)) : Is(Bool.or(_, Bool.and(fit, Bool.and(Y.Names.in(asked, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(p, open)))))); {==}),
      (%Equal.sym(Bool, V.Names.same(asked, asked), True{}, names_same(asked)) : Is(Bool.or(Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit})), _)); By.bool(Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit})), b2 => Is(Bool.or(b2, True{})), {==}, {==}))))

# each job that is picked has the step that is wanted
def fit_step(j: V.Job, +first: Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.fit(j, first, step, i, x, ps, ones)) == step : Nat}:
  match j:
    case V.Job{_, _, _, _, _, True{}}:
      h
    case V.Job{_, _, _, _, _, False{}}:
      {==}

def plain_step(plain: Names(), j: V.Job, +first: Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.plain(plain, j, first, step, i, x, ps, ones)) == step : Nat}:
  match plain:
    case Con{+k, +ks}:
      fit_step(V.Job.of(plain, step, i, x, ps, ones), first, step, i, x, ps, ones, {==})
    case Nil{}:
      fit_step(j, first, step, i, x, ps, ones, h)

def pick_step(j: V.Job, plain: Unit -> Names(), +first: Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.pick(j, plain, first, step, i, x, ps, ones)) == step : Nat}:
  match j:
    case V.Job{_, _, _, _, Nil{}, True{}}:
      h
    case V.Job{+asked, +p, +old, +b, Nil{}, False{}}:
      plain_step(plain(Unit{}), j, first, step, i, x, ps, ones, h)
    case V.Job{+asked, +p, +old, +b, Con{+c, +cs}, +fit}:
      plain_step(plain(Unit{}), j, first, step, i, x, ps, ones, h)

# The next page takes the same run
# --------------------------------

# whatever is paid of the run, it is the one that is taken when it waits
def Stays(+i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, w: V.Work) -> Type:
  match w:
    case V.Work.idle{+t}:
      {V.Work.of(t, i, names, over, qs, again) == w : V.Work}
    case V.Work.run{+t, V.Run{+j, +l0}}:
      @+l: Nat -> Is(Nat.is_le(l, l0)) -> {V.Work.of(V.Tried.wait(t, V.Run{j, l}), i, names, over, qs, again) == V.Work.run{t, V.Run{j, l}} : V.Work}

# what the work is with other runs that wait
def Like(+i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>, -F: Runs() -> V.Work) -> Type:
  @-runs: Runs() -> {V.Work.of(V.Tried{world, x, parts, ones, fails, runs, glances}, i, names, over, qs, again) == F(runs) : V.Work}

def want_stays(ws: List<&2, V.Want>, +runs: Runs(), +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>,
  l: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs => V.Work.want(ws, i, over, world, x, parts, ones, fails, rs, glances))) -> Stays(i, names, over, qs, again, V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances)):
  match ws:
    case Nil{}:
      l(runs)
    case Con{V.Want{+ks, +step}, +rest}:
      +all : List<&2, V.Want> = ws
      +n = Nat.max(step, V.Wants.step(rest))
      +j0 = V.Job.of(V.Wants.names(all), n, i, x, parts, ones)
      {\{V.Job: +asked => +p => +old => +b => +choices => +fit => l2 => hj2 => (+new = V.Run.of(V.Job{asked, p, old, b, choices, fit}); +open = Sl.Instance.open(i); {\{Least: \{V.Run: +j3 => +l0 => +rest2 => e => +s => +m => (%Equal.sym(V.Taken, V.Runs.take(runs, n, asked, p, open, new), V.Taken{V.Run{j3, l0}, rest2}, e) : Stays(i, names, over, qs, again, V.Work.taken(_, world, x, parts, ones, fails, glances)); +n2 => hn => Equal.trans(V.Work, V.Work.of(V.Tried{world, x, parts, ones, fails, Con{V.Run{j3, n2}, rest2}, glances}, i, names, over, qs, again), V.Work.taken(V.Runs.take(Con{V.Run{j3, n2}, rest2}, n, asked, p, open, new), world, x, parts, ones, fails, glances), V.Work.run{V.Tried{world, x, parts, ones, fails, rest2, glances}, V.Run{j3, n2}}, l2(Con{V.Run{j3, n2}, rest2}), Equal.cong(V.Taken, V.Work, y => V.Work.taken(y, world, x, parts, ones, fails, glances), V.Runs.take(Con{V.Run{j3, n2}, rest2}, n, asked, p, open, new), V.Taken{V.Run{j3, n2}, rest2}, {\{V.Job: +asked2 => +p2 => +old2 => +b2 => +choices2 => +fit2 => s2 => (+r : V.Run = V.Run{V.Job{asked2, p2, old2, b2, choices2, fit2}, n2}; +z = V.Runs.take(rest2, n, asked, p, open, new); %Equal.sym(Bool, V.Run.is_less(r, n, asked, p, open, V.Run.left(V.Taken.r(z))), True{}, both(V.Run.serves(r, n, asked, p, open), Nat.is_le(n2, V.Run.left(V.Taken.r(z))), s2, K.le.trans(n2, l0, V.Run.left(V.Taken.r(z)), hn, m))) : {V.Taken.if(_, r, rest2, z) == V.Taken{r, rest2} : V.Taken}; {==}); \{}} : @j2: V.Job -> @s2: Serves(V.Run{j2, l0}, n, asked, p, open) -> {V.Runs.take(Con{V.Run{j2, n2}, rest2}, n, asked, p, open, new) == V.Taken{V.Run{j2, n2}, rest2} : V.Taken}}(j3, s)))); \{}}; \{}} : @h2: Least<V.Runs.take(runs, n, asked, p, open, new), n, asked, p, open, new> -> Stays(i, names, over, qs, again, V.Work.taken(V.Runs.take(runs, n, asked, p, open, new), world, x, parts, ones, fails, glances))}(least(runs, n, asked, p, open, new, own(n, asked, p, old, b, choices, fit, open, hj2)))); \{}} : @+j4: V.Job -> @l2: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs2 => V.Work.taken(V.Runs.best(rs2, n, j4, Sl.Instance.open(i)), world, x, parts, ones, fails, glances)) -> @hj2: {Job.step(j4) == n : Nat} -> Stays(i, names, over, qs, again, V.Work.taken(V.Runs.best(runs, n, j4, Sl.Instance.open(i)), world, x, parts, ones, fails, glances))}(V.Job.pick(j0, u => V.Wants.plain(all, over), ks, n, i, x, parts, ones), l, pick_step(j0, u => V.Wants.plain(all, over), ks, n, i, x, parts, ones, {==}))

def of_stays(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Stays(i, names, over, qs, again, V.Work.of(t, i, names, over, qs, again)):
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances}:
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(again)), first => @l: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs => V.Work.then(first, ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, rs, glances)) -> Stays(i, names, over, qs, again, V.Work.then(first, ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances)), l => want_stays(ws, runs, i, names, over, qs, again, world, x, parts, ones, fails, glances, l), l => want_stays(V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), runs, i, names, over, qs, again, world, x, parts, ones, fails, glances, l))(r => {==})

# Two pages, and one
# ------------------
#
# st: the core that stays. Both sides take the same first steps with it, so a proof splits it once for both; at the cut
# it stays what it is (Norm): the core that stays, when the instance fits, and none when it does not

def Norm(-fits: Unit -> Bool, st: V.Stay) -> Data:
  match st:
    case V.Stay.kept{_, _}:
      Unit
    case V.Stay.none{}:
      {fits(Unit{}) == False{} : Bool}

# a page takes again the core that stays
def or_norm(-fits: Unit -> Bool, st: V.Stay, -x: Sh.Shelf, -ks: Unit -> List<&2, List<&2, Word(8n)>>, h: Norm(fits, st)) -> {V.Stay.or(fits, st, x, ks) == st : V.Stay}:
  match st:
    case V.Stay.kept{_, _}:
      {==}
    case V.Stay.none{}:
      %Equal.sym(Bool, fits(Unit{}), False{}, h) : {V.Stay.new(_, x, ks) == st : V.Stay}
      {==}

# a new core that stays is kept, or none when the instance does not fit
def new_norm(-fits: Unit -> Bool, b: Bool, e: {fits(Unit{}) == b : Bool}, -x: Sh.Shelf, -ks: Unit -> List<&2, List<&2, Word(8n)>>) -> Norm(fits, V.Stay.new(b, x, ks)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      e

# x: what the first page leaves, and s its core. y: what one page with all the fuel leaves. b: the fuel of the second page
type Cut<-i: S.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, S.Question>, -again: Bool, -fits: Unit -> Bool, -b: Nat, -x: V.Worked & V.Stay, -y: V.Worked & V.Stay> is Data:
  Cut.idle{n: Nat, t: V.Tried, -s: V.Stay, ex: {x == (V.Worked{n, t}, s) : V.Worked & V.Stay}, ey: {Pair.fst(V.Worked, V.Stay, y) == V.Worked{Nat.add(n, b), t} : V.Worked},
    et: {Pair.fst(V.Worked, V.Stay, V.Work.all(b, t, i, names, over, qs, again, fits, s)) == V.Worked{b, t} : V.Worked}}
  Cut.wait{t: V.Tried, -s: V.Stay, ex: {x == (V.Worked{0n, t}, s) : V.Worked & V.Stay}, ey: {Pair.fst(V.Worked, V.Stay, V.Work.all(b, t, i, names, over, qs, again, fits, s)) == Pair.fst(V.Worked, V.Stay, y) : V.Worked}}

def go_idle(n: Nat, -t: V.Tried, -i: S.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, S.Question>, -again: Bool, -st: V.Stay) -> {V.Work.go(n, V.Work.idle{t}, i, names, over, qs, again, st) == (V.Worked{n, t}, st) : V.Worked & V.Stay}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def ran_cut(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +a: Nat, +b: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, hn: Norm(fits, st), ih: @w: V.Work -> @st: V.Stay -> Stays(i, names, over, qs, again, w) -> Norm(fits, st) -> Cut<i, names, over, qs, again, fits, b, V.Work.go(a, w, i, names, over, qs, again, st), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st)>) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)), V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st))>:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      {\{True: {\{Tuple: +bs => c2 => ih(V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), t), i, names, over, qs, again), V.Stay.kept{c2, at}, of_stays(V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), t), i, names, over, qs, again), Unit{}); \{}} : @r2: List<&2, Word(8n)> & Cr.Core -> Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), t, at), i, names, over, qs, again), w3 => st3 => V.Work.go(a, w3, i, names, over, qs, again, st3)), V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), t, at), i, names, over, qs, again), w3 => st3 => V.Work.go(Nat.add(a, b), w3, i, names, over, qs, again, st3))>}(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c)); \{False: ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.kept{c, at}, of_stays(V.Tried.run(j, t), i, names, over, qs, again), hn); \{}}} : @held2: Bool -> Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.ran(V.Job.held(held2, j, t, c, at), i, names, over, qs, again), w4 => st4 => V.Work.go(a, w4, i, names, over, qs, again, st4)), V.Work.paid(V.Work.ran(V.Job.held(held2, j, t, c, at), i, names, over, qs, again), w4 => st4 => V.Work.go(Nat.add(a, b), w4, i, names, over, qs, again, st4))>}(V.Names.held(V.Job.asked(j), at))
    case True{} V.Stay.none{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st, of_stays(V.Tried.run(j, t), i, names, over, qs, again), hn)
    case False{} st:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st, of_stays(V.Tried.run(j, t), i, names, over, qs, again), hn)

def pay_cut(+j: V.Job, l: Nat, +t: V.Tried, st: V.Stay, +a: Nat, +b: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, h: Stays(i, names, over, qs, again, V.Work.run{t, V.Run{j, l}}), hn: Norm(fits, st), ih: @w: V.Work -> @st: V.Stay -> Stays(i, names, over, qs, again, w) -> Norm(fits, st) -> Cut<i, names, over, qs, again, fits, b, V.Work.go(a, w, i, names, over, qs, again, st), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st)>) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.pay(V.Run{j, l}, t, i, names, over, qs, again, st), w => st => V.Work.go(a, w, i, names, over, qs, again, st)), V.Work.paid(V.Work.pay(V.Run{j, l}, t, i, names, over, qs, again, st), w => st => V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st))>:
  match l:
    case 0n:
      ran_cut(V.Job.stays(j), j, t, st, a, b, i, names, over, qs, again, fits, hn, ih)
    case 1n:
      ran_cut(V.Job.stays(j), j, t, st, a, b, i, names, over, qs, again, fits, hn, ih)
    case 1n+(1n+(+l)):
      ih(V.Work.run{t, V.Run{j, 1n+l}}, st, +n => hn2 => h(n, K.le.trans(n, 1n+l, 2n+l, hn2, K.le.succ(l, l, K.le.refl(l)))), hn)

def go_cut(a: Nat, +b: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, st: V.Stay, h: Stays(i, names, over, qs, again, w), hn: Norm(fits, st)) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.go(a, w, i, names, over, qs, again, st), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st)>:
  match a w h:
    case +a V.Work.idle{+t} h:
      Cut.idle{a, t, st, go_idle(a, t, i, names, over, qs, again, st), Equal.cong(V.Worked & V.Stay, V.Worked, z => Pair.fst(V.Worked, V.Stay, z), V.Work.go(Nat.add(a, b), V.Work.idle{t}, i, names, over, qs, again, st), (V.Worked{Nat.add(a, b), t}, st), go_idle(Nat.add(a, b), t, i, names, over, qs, again, st)), {\{Zero: {==}; \{Succ: +m => Equal.cong(V.Work, V.Worked, w2 => Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m, w2, i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names)))), V.Work.of(t, i, names, over, qs, again), V.Work.idle{t}, h); \{}}} : @b2: Nat -> {Pair.fst(V.Worked, V.Stay, V.Work.all(b2, t, i, names, over, qs, again, fits, st)) == V.Worked{b2, t} : V.Worked}}(b)}
    case 0n V.Work.run{+t, V.Run{+j, +l}} h:
      Cut.wait{V.Tried.wait(t, V.Run{j, l}), st, {==}, {\{Zero: {==}; \{Succ: +m2 => (%Equal.sym(V.Stay, V.Stay.or(fits, st, V.Tried.x(V.Tried.wait(t, V.Run{j, l})), u2 => V.Asks.names(qs, names)), st, or_norm(fits, st, V.Tried.x(V.Tried.wait(t, V.Run{j, l})), u2 => V.Asks.names(qs, names), hn)) : {Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m2, V.Work.of(V.Tried.wait(t, V.Run{j, l}), i, names, over, qs, again), i, names, over, qs, again, _)) == Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m2, V.Work.run{t, V.Run{j, l}}, i, names, over, qs, again, st)) : V.Worked}; Equal.cong(V.Work, V.Worked, w3 => Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m2, w3, i, names, over, qs, again, st)), V.Work.of(V.Tried.wait(t, V.Run{j, l}), i, names, over, qs, again), V.Work.run{t, V.Run{j, l}}, h(l, K.le.refl(l)))); \{}}} : @b3: Nat -> {Pair.fst(V.Worked, V.Stay, V.Work.all(b3, V.Tried.wait(t, V.Run{j, l}), i, names, over, qs, again, fits, st)) == Pair.fst(V.Worked, V.Stay, V.Work.go(b3, V.Work.run{t, V.Run{j, l}}, i, names, over, qs, again, st)) : V.Worked}}(b)}
    case 1n+(+a) V.Work.run{+t, V.Run{+j, l}} h:
      pay_cut(j, l, t, st, a, b, i, names, over, qs, again, fits, h, hn, +w => st => h => hn => go_cut(a, b, w, i, names, over, qs, again, fits, st, h, hn))

def all_cut(a: Nat, +b: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.all(a, t, i, names, over, qs, again, fits, st), V.Work.all(Nat.add(a, b), t, i, names, over, qs, again, fits, st)>:
  match a st:
    case 0n st:
      Cut.wait{t, st, {==}, {==}}
    case 1n+(+a) V.Stay.none{}:
      +f = fits(Unit{})
      go_cut(1n+a, b, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, fits, V.Stay.new(f, V.Tried.x(t), u => V.Asks.names(qs, names)), of_stays(t, i, names, over, qs, again), new_norm(fits, f, {==}, V.Tried.x(t), u => V.Asks.names(qs, names)))
    case 1n+(+a) V.Stay.kept{_, +at}:
      go_cut(1n+a, b, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, fits, st, of_stays(t, i, names, over, qs, again), Unit{})

def Worked.n(x: V.Worked) -> Nat:
  match x:
    case V.Worked{n, _}:
      n

def ran_least(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +a: Nat, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, ih: @w: V.Work -> @st: V.Stay -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m))) -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)))), m)):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      {\{True: {\{Tuple: +bs => c2 => ih(V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(V.Job.again(j, t)), V.Tried.x(t)), bs, V.Job.again(j, t), t), i, names, over, qs, again), V.Stay.kept{c2, at}); \{}} : @r2: List<&2, Word(8n)> & Cr.Core -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r2, V.Job.again(j, t), t, at), i, names, over, qs, again), w3 => st3 => V.Work.go(a, w3, i, names, over, qs, again, st3)))), m))}(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c)); \{False: ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.kept{c, at}); \{}}} : @held2: Bool -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.held(held2, j, t, c, at), i, names, over, qs, again), w4 => st4 => V.Work.go(a, w4, i, names, over, qs, again, st4)))), m))}(V.Names.held(V.Job.asked(j), at))
    case True{} V.Stay.none{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st)
    case False{} st:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st)

def pay_least(r: V.Run, +t: V.Tried, st: V.Stay, +a: Nat, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, ih: @w: V.Work -> @st: V.Stay -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m))) -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.pay(r, t, i, names, over, qs, again, st), w => st => V.Work.go(a, w, i, names, over, qs, again, st)))), m)):
  match r:
    case V.Run{+j, 0n}:
      ran_least(V.Job.stays(j), j, t, st, a, m, i, names, over, qs, again, ih)
    case V.Run{+j, 1n}:
      ran_least(V.Job.stays(j), j, t, st, a, m, i, names, over, qs, again, ih)
    case V.Run{+j, 1n+(1n+(+l))}:
      ih(V.Work.run{t, V.Run{j, 1n+l}}, st)

# m: a bound of a
def go_least(+a: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, +m: Nat, hm: Is(Nat.is_le(a, m))) -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m)):
  match a w:
    case +a V.Work.idle{+t}:
      %Equal.sym(V.Worked & V.Stay, V.Work.go(a, V.Work.idle{t}, i, names, over, qs, again, st), (V.Worked{a, t}, st), go_idle(a, t, i, names, over, qs, again, st)) : Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, _)), m))
      hm
    case 0n V.Work.run{_, _}:
      K.le.of_zero(m)
    case 1n+(+a) V.Work.run{+t, +r}:
      pay_least(r, t, st, a, m, i, names, over, qs, again, +w => st => go_least(a, w, i, names, over, qs, again, st, m, K.le.trans(a, 1n+a, m, K.le.succ(a, a, K.le.refl(a)), hm)))

# no more is left than there was
def all_least(a: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay) -> Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.all(a, t, i, names, over, qs, again, fits, st))), a)):
  match a:
    case 0n:
      {==}
    case 1n+(+a):
      go_least(1n+a, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names)), 1n+a, K.le.refl(1n+a))

# After the first page
# --------------------
#
# When each question had an answer, the core can get larger sizes too. That tells more, and nothing less.

def At(n: Nat, w: V.Work, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool, st: V.Stay) -> V.Tried:
  G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.go(n, w, i, names, over, qs, again, st)))

# the page with larger sizes tells at least as much. st: the core that stays. Without larger sizes the work stops where
# the other one goes on, so the first run is a prefix of the second, and a proof splits st once for both
def Tells(+n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, st: V.Stay) -> Type:
  +w = w
  G.Grows<At(n, w, i, names, over, qs, False{}, st), At(n, w, i, names, over, qs, True{}, st)>

def Runs.tell(+n: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>) -> Type:
  @r: V.Run -> @u: V.Tried -> @st: V.Stay -> W.Work.Ok(i, V.Work.run{u, r}) -> Sp.Stay.Part<st, i> -> St.Stay.Fits(i, st) -> Wd.World.Is(i, u) -> Tells(n, V.Work.run{u, r}, i, names, over, qs, st)

def of_more(+n: Nat, t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, st: V.Stay, h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t), go: Runs.tell(n, i, names, over, qs)) ->
  G.Grows<At(n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}, st), At(n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{}, st)>:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} +h:
      {\{Nil: (+ms = V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over); +w = V.Work.want(ms, i, over, world, x, parts, ones, fails, runs, glances); +t3 = {V.Tried{world, x, parts, ones, fails, runs, glances} : V.Tried}; %Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t3}, i, names, over, qs, False{}, st), (V.Worked{n, t3}, st), go_idle(n, t3, i, names, over, qs, False{}, st)) : G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, _)), At(n, w, i, names, over, qs, True{}, st)>; Wd.go_by(n, w, i, names, over, qs, True{}, st, W.want(ms, i, over, world, x, parts, ones, fails, runs, glances, h), hs, sf, Wd.grows_world(t3, G.Work.t(w), i, G.want(ms, i, over, world, x, parts, ones, fails, runs, glances), ew), y => G.Grows<t3, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))>, y => _ => g2 => _ => G.then(t3, G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, y)), G.want(ms, i, over, world, x, parts, ones, fails, runs, glances), g2))); \{Con: +w0 => +rest => (+w = V.Work.want(Con{w0, rest}, i, over, world, x, parts, ones, fails, runs, glances); {\{V.Work.idle: +t2 => _ => +ew2 => (%Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t2}, i, names, over, qs, False{}, st), (V.Worked{n, t2}, st), go_idle(n, t2, i, names, over, qs, False{}, st)) : G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, _)), At(n, V.Work.idle{t2}, i, names, over, qs, True{}, st)>; %Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t2}, i, names, over, qs, True{}, st), (V.Worked{n, t2}, st), go_idle(n, t2, i, names, over, qs, True{}, st)) : G.Grows<t2, G.Worked.t(Pair.fst(V.Worked, V.Stay, _))>; G.same(t2)); \{V.Work.run: +t2 => +r => h2 => +ew2 => go(r, t2, st, h2, hs, sf, ew2); \{}}} : @w2: V.Work -> @h3: W.Work.Ok(i, w2) -> @+ew2: Wd.World.Is(i, G.Work.t(w2)) -> Tells(n, w2, i, names, over, qs, st)}(w, W.want(Con{w0, rest}, i, over, world, x, parts, ones, fails, runs, glances, h), Wd.grows_world(V.Tried{world, x, parts, ones, fails, runs, glances}, G.Work.t(w), i, G.want(Con{w0, rest}, i, over, world, x, parts, ones, fails, runs, glances), ew))); \{}}} : @ws2: List<&2, V.Want> -> G.Grows<At(n, V.Work.then(Bool.or(V.Wants.any(ws2), True{}), ws2, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, False{}, st), At(n, V.Work.then(Bool.or(V.Wants.any(ws2), False{}), ws2, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, True{}, st)>}(V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over))

# what a run left, and its core, go on the same in both
def ran_more(y: V.Tried & V.Stay, +n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, ht: Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)), hs: Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i>, +sf: St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)),
  +ew: Wd.World.Is(i, Pair.fst(V.Tried, V.Stay, y)), go: Runs.tell(n, i, names, over, qs)) -> G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(y, i, names, over, qs, False{}), w => st => V.Work.go(n, w, i, names, over, qs, False{}, st)))), G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(y, i, names, over, qs, True{}), w => st => V.Work.go(n, w, i, names, over, qs, True{}, st))))>:
  match y:
    case (+u, st):
      of_more(n, u, i, names, over, qs, st, ht, hs, sf, ew, go)

def go_more(n: Nat, r: V.Run, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, st: V.Stay, h: W.Work.Ok(i, V.Work.run{t, r}), hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t)) -> Tells(n, V.Work.run{t, r}, i, names, over, qs, st):
  match n r h:
    case 0n +r _:
      G.same(V.Tried.wait(t, r))
    case 1n+n V.Run{+j, 1n+(1n++l)} Sp.And{ht, Sp.And{hj, fits}}:
      go_more(n, V.Run{j, 1n+l}, t, i, names, over, qs, st, Sp.And{ht, Sp.And{hj, N.fits.pred(32n, 1n+l, fits)}}, hs, sf, ew)
    case 1n+(+n) V.Run{+j, 1n} Sp.And{+ht, Sp.And{+hj, _}}:
      Wd.ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, ht, hs, sf, ew, y => G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(y, i, names, over, qs, False{}), w => st => V.Work.go(n, w, i, names, over, qs, False{}, st)))), G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(y, i, names, over, qs, True{}), w => st => V.Work.go(n, w, i, names, over, qs, True{}, st))))>,
        y => ht2 => g => hs2 => sf2 => ran_more(y, n, t, i, names, over, qs, ht2, hs2, sf2, Wd.grows_world(t, Pair.fst(V.Tried, V.Stay, y), i, g, ew), r => u => st => h => hs => sf => ew => go_more(n, r, u, i, names, over, qs, st, h, hs, sf, ew)))
    case 1n+(+n) V.Run{+j, 0n} Sp.And{+ht, Sp.And{+hj, _}}:
      Wd.ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, ht, hs, sf, ew, y => G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(y, i, names, over, qs, False{}), w => st => V.Work.go(n, w, i, names, over, qs, False{}, st)))), G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(y, i, names, over, qs, True{}), w => st => V.Work.go(n, w, i, names, over, qs, True{}, st))))>,
        y => ht2 => g => hs2 => sf2 => ran_more(y, n, t, i, names, over, qs, ht2, hs2, sf2, Wd.grows_world(t, Pair.fst(V.Tried, V.Stay, y), i, g, ew), r => u => st => h => hs => sf => ew => go_more(n, r, u, i, names, over, qs, st, h, hs, sf, ew)))

def all_more(n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, fits: Unit -> Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, +ew: Wd.World.Is(i, t)) ->
  G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.all(n, t, i, names, over, qs, False{}, fits, st))), G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.all(n, t, i, names, over, qs, True{}, fits, st)))>:
  match n:
    case 0n:
      G.same(t)
    case 1n+(+n):
      +ks = V.Asks.names(qs, names)
      +fi = V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)))
      Co.with_fits(st, i, hs, G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.all(1n+n, t, i, names, over, qs, False{}, fits, st))), G.Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.all(1n+n, t, i, names, over, qs, True{}, fits, st)))>,
        hs2 => sf => {\{St.Or.Is: st2 => e => hs3 => +sf2 => (%Equal.sym(V.Stay, V.Stay.or(fits, st, V.Tried.x(t), u => ks), st2, e) : G.Grows<At(1n+n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}, _), At(1n+n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{}, _)>; of_more(1n+n, t, i, names, over, qs, st2, h, hs3, sf2, ew, r2 => u2 => st2 => h2 => hs3 => sf2 => ew2 => go_more(1n+n, r2, u2, i, names, over, qs, st2, h2, hs3, sf2, ew2))); \{}} : @o2: St.Or.Is<i, V.Stay.or(fits, st, V.Tried.x(t), u => ks)> -> G.Grows<At(1n+n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}, V.Stay.or(fits, st, V.Tried.x(t), u => ks)), At(1n+n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{}, V.Stay.or(fits, st, V.Tried.x(t), u => ks))>}(St.or_is(fits, st, V.Tried.x(t), u => ks, i, u => St.fresh_part(V.Tried.x(t), ks, i, Wd.shelf_for(t, i, h, ew), Equal.trans(Bool, fi, fits(Unit{}), True{}, Equal.sym(Bool, fits(Unit{}), fi, hf), u)), hs2, hf, sf)))
