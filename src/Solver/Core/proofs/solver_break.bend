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
import ./ctx.bend as Ctx

# The work of the core over a page break
# ======================================
#
# Work.all with a + b units leaves what it leaves with a units and then with b units. The run that is not paid whole
# waits, and the next page takes it again.

def Runs() -> Data:
  List<&2, V.Run>

def and_l(a: Bool, -b: Bool, h: Ctx.Is(Bool.and(a, b))) -> Ctx.Is(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and_r(a: Bool, -b: Bool, h: Ctx.Is(Bool.and(a, b))) -> Ctx.Is(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(Ctx.Is(b), h)

def both(a: Bool, -b: Bool, ha: Ctx.Is(a), hb: Ctx.Is(b)) -> Ctx.Is(Bool.and(a, b)):
  match a:
    case True{}:
      hb
    case False{}:
      ha

# The run that is taken
# ---------------------

def Serves(r: V.Run, step: Nat, ks: Ctx.Names(), c: V.Part, open: Ctx.Names()) -> Data:
  Ctx.Is(V.Run.serves(r, step, ks, c, open))

# it serves the names, and no other one that does has less left
type Least<-t: V.Taken, -step: Nat, -ks: Ctx.Names(), -c: V.Part, -open: Ctx.Names(), -new: V.Run> is Data:
  Least{r: V.Run, rest: Runs(), e: {t == V.Taken{r, rest} : V.Taken}, s: Serves(r, step, ks, c, open), m: Ctx.Is(Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))))}

def left_if(b: Bool, +x: V.Run, +xs: Runs(), +z: V.Taken, +y: Nat, hx: Ctx.Is(b) -> Ctx.Is(Nat.is_le(y, V.Run.left(x))), hz: Ctx.Is(Nat.is_le(y, V.Run.left(V.Taken.r(z))))) -> Ctx.Is(Nat.is_le(y, V.Run.left(V.Taken.r(V.Taken.if(b, x, xs, z))))):
  match b z:
    case True{} z:
      hx({==})
    case False{} V.Taken{s, more}:
      hz

# what is not less has as much left, when it serves
def not_less(s: Bool, l: Bool, +x: Nat, +y: Nat, el: {Nat.is_le(x, y) == l : Bool}, h: {Bool.and(s, l) == False{} : Bool}, hs: Ctx.Is(s)) -> Ctx.Is(Nat.is_le(y, x)):
  match s l:
    case True{} True{}:
      K.ft(Ctx.Is(Nat.is_le(y, x)), h)
    case True{} False{}:
      Fu.le.other(x, y, el)
    case False{} _:
      K.ff(Ctx.Is(Nat.is_le(y, x)), hs)

def least_step(l: Bool, +x: V.Run, +xs: Runs(), +step: Nat, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +new: V.Run, +r: V.Run, +rest: Runs(), +e: {V.Runs.take(xs, step, ks, c, open, new) == V.Taken{r, rest} : V.Taken},
  +el: {V.Run.is_less(x, step, ks, c, open, V.Run.left(r)) == l : Bool}, s: Serves(r, step, ks, c, open), m: Ctx.Is(Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))))) ->
  Least<V.Taken.if(l, x, xs, V.Taken{r, rest}), step, ks, c, open, new>:
  match l:
    case True{}:
      Least{x, xs, {==}, and_l(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), el),
        (%Equal.sym(V.Taken, V.Runs.take(xs, step, ks, c, open, new), V.Taken{r, rest}, e) : Ctx.Is(Nat.is_le(V.Run.left(x), V.Run.left(V.Taken.r(_)))); and_r(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), el))}
    case False{}:
      +z = V.Runs.take(rest, step, ks, c, open, new)
      Least{r, Con{x, rest}, {==}, s,
        left_if(V.Run.is_less(x, step, ks, c, open, V.Run.left(V.Taken.r(z))), x, rest, z, V.Run.left(r),
          h => not_less(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), V.Run.left(x), V.Run.left(r), {==}, el, and_l(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(V.Taken.r(z))), h)), m)}

def least_con(+x: V.Run, +xs: Runs(), +step: Nat, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +new: V.Run, h: Least<V.Runs.take(xs, step, ks, c, open, new), step, ks, c, open, new>) -> Least<V.Runs.take(Con{x, xs}, step, ks, c, open, new), step, ks, c, open, new>:
  match h:
    case Least{+r, +rest, +e, s, m}:
      %Equal.sym(V.Taken, V.Runs.take(xs, step, ks, c, open, new), V.Taken{r, rest}, e) : Least<V.Taken.if(V.Run.is_less(x, step, ks, c, open, V.Run.left(V.Taken.r(_))), x, xs, _), step, ks, c, open, new>
      least_step(V.Run.is_less(x, step, ks, c, open, V.Run.left(r)), x, xs, step, ks, c, open, new, r, rest, e, {==}, s, m)

def least(runs: Runs(), +step: Nat, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +new: V.Run, hs: Serves(new, step, ks, c, open)) -> Least<V.Runs.take(runs, step, ks, c, open, new), step, ks, c, open, new>:
  match runs:
    case Nil{}:
      Least{new, Nil{}, {==}, hs, K.le.refl(V.Run.left(new))}
    case Con{+x, +xs}:
      least_con(x, xs, step, ks, c, open, new, least(xs, step, ks, c, open, new, hs))

# the run that is taken stays the one, whatever is paid of it
def taken_again(j: V.Job, +l0: Nat, +l: Nat, +rest: Runs(), +step: Nat, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +new: V.Run, hl: Ctx.Is(Nat.is_le(l, l0)), s: Serves(V.Run{j, l0}, step, ks, c, open), m: Ctx.Is(Nat.is_le(l0, V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))))) ->
  {V.Runs.take(Con{V.Run{j, l}, rest}, step, ks, c, open, new) == V.Taken{V.Run{j, l}, rest} : V.Taken}:
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +r : V.Run = V.Run{V.Job{asked, p, old, b, choices, fit}, l}
      +z = V.Runs.take(rest, step, ks, c, open, new)
      %Equal.sym(Bool, V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(z))), True{}, both(V.Run.serves(r, step, ks, c, open), Nat.is_le(l, V.Run.left(V.Taken.r(z))), s, K.le.trans(l, l0, V.Run.left(V.Taken.r(z)), hl, m))) :
        {V.Taken.if(_, r, rest, z) == V.Taken{r, rest} : V.Taken}
      {==}

# a new run serves its own names
def names_same(ks: Ctx.Names()) -> Ctx.Is(V.Names.same(ks, ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      both(Sd.Name.is_eq(k, k), V.Names.same(rest, rest), Np.name.refl(k), names_same(rest))

def Job.step(j: V.Job) -> Nat:
  match j:
    case V.Job{_, _, _, step, _, _}:
      step

def or_true(b: Bool) -> Ctx.Is(Bool.or(b, True{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def own(+step: Nat, +asked: Ctx.Names(), +p: V.Part, +old: V.Part, +b: Nat, +choices: List<&2, Sl.Choice>, +fit: Bool, +open: Ctx.Names(), eb: {b == step : Nat}) -> Serves(V.Run.of(V.Job{asked, p, old, b, choices, fit}), step, asked, p, open):
  +on = Bool.or(Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit})), V.Names.same(asked, asked))
  both(Nat.is_le(step, b), Bool.and(V.Job.serves(V.Job{asked, p, old, b, choices, fit}, asked, p, open), on),
    (%Equal.sym(Nat, b, step, eb) : Ctx.Is(Nat.is_le(step, _)); K.le.refl(step)),
    both(V.Job.serves(V.Job{asked, p, old, b, choices, fit}, asked, p, open), on,
      (%Equal.sym(Bool, V.Names.same(asked, asked), True{}, names_same(asked)) : Ctx.Is(Bool.or(_, Bool.and(fit, Bool.and(Y.Names.in(asked, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(p, open)))))); {==}),
      (%Equal.sym(Bool, V.Names.same(asked, asked), True{}, names_same(asked)) : Ctx.Is(Bool.or(Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit})), _)); or_true(Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit}))))))

# each job that is picked has the step that is wanted
def fit_step(j: V.Job, +first: Ctx.Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.fit(j, first, step, i, x, ps, ones)) == step : Nat}:
  match j:
    case V.Job{_, _, _, _, _, True{}}:
      h
    case V.Job{_, _, _, _, _, False{}}:
      {==}

def plain_step(plain: Ctx.Names(), j: V.Job, +first: Ctx.Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.plain(plain, j, first, step, i, x, ps, ones)) == step : Nat}:
  match plain:
    case Con{+k, +ks}:
      fit_step(V.Job.of(Con{k, ks}, step, i, x, ps, ones), first, step, i, x, ps, ones, {==})
    case Nil{}:
      fit_step(j, first, step, i, x, ps, ones, h)

def pick_step(j: V.Job, plain: Unit -> Ctx.Names(), +first: Ctx.Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.pick(j, plain, first, step, i, x, ps, ones)) == step : Nat}:
  match j:
    case V.Job{asked, p, old, b, Nil{}, True{}}:
      h
    case V.Job{+asked, +p, +old, +b, Nil{}, False{}}:
      plain_step(plain(Unit{}), V.Job{asked, p, old, b, Nil{}, False{}}, first, step, i, x, ps, ones, h)
    case V.Job{+asked, +p, +old, +b, Con{+c, +cs}, +fit}:
      plain_step(plain(Unit{}), V.Job{asked, p, old, b, Con{c, cs}, fit}, first, step, i, x, ps, ones, h)

# The next page takes the same run
# --------------------------------

# whatever is paid of the run, it is the one that is taken when it waits
def Stays(+i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, w: V.Work) -> Type:
  match w:
    case V.Work.idle{+t}:
      {V.Work.of(t, i, names, over, qs, again) == V.Work.idle{t} : V.Work}
    case V.Work.run{+t, V.Run{+j, +l0}}:
      @+l: Nat -> Ctx.Is(Nat.is_le(l, l0)) -> {V.Work.of(V.Tried.wait(t, V.Run{j, l}), i, names, over, qs, again) == V.Work.run{t, V.Run{j, l}} : V.Work}

# what the work is with other runs that wait
def Like(+i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>, -F: Runs() -> V.Work) -> Type:
  @-runs: Runs() -> {V.Work.of(V.Tried{world, x, parts, ones, fails, runs, glances}, i, names, over, qs, again) == F(runs) : V.Work}

def job_least(-t: V.Taken, +step: Nat, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names(), +new: V.Run, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>,
  l: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs => V.Work.taken(V.Runs.take(rs, step, ks, c, open, new), world, x, parts, ones, fails, glances)), h: Least<t, step, ks, c, open, new>) -> Stays(i, names, over, qs, again, V.Work.taken(t, world, x, parts, ones, fails, glances)):
  match h:
    case Least{V.Run{+j, +l0}, +rest, e, +s, +m}:
      %Equal.sym(V.Taken, t, V.Taken{V.Run{j, l0}, rest}, e) : Stays(i, names, over, qs, again, V.Work.taken(_, world, x, parts, ones, fails, glances))
      +n => hn => Equal.trans(V.Work, V.Work.of(V.Tried{world, x, parts, ones, fails, Con{V.Run{j, n}, rest}, glances}, i, names, over, qs, again), V.Work.taken(V.Runs.take(Con{V.Run{j, n}, rest}, step, ks, c, open, new), world, x, parts, ones, fails, glances), V.Work.run{V.Tried{world, x, parts, ones, fails, rest, glances}, V.Run{j, n}},
        l(Con{V.Run{j, n}, rest}),
        Equal.cong(V.Taken, V.Work, y => V.Work.taken(y, world, x, parts, ones, fails, glances), V.Runs.take(Con{V.Run{j, n}, rest}, step, ks, c, open, new), V.Taken{V.Run{j, n}, rest}, taken_again(j, l0, n, rest, step, ks, c, open, new, hn, s, m)))

def job_stays(+j: V.Job, +runs: Runs(), +step: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>,
  l: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs => V.Work.taken(V.Runs.best(rs, step, j, Sl.Instance.open(i)), world, x, parts, ones, fails, glances)), hj: {Job.step(j) == step : Nat}) ->
  Stays(i, names, over, qs, again, V.Work.taken(V.Runs.best(runs, step, j, Sl.Instance.open(i)), world, x, parts, ones, fails, glances)):
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +new = V.Run.of(V.Job{asked, p, old, b, choices, fit})
      +open = Sl.Instance.open(i)
      job_least(V.Runs.take(runs, step, asked, p, open, new), step, asked, p, open, new, i, names, over, qs, again, world, x, parts, ones, fails, glances, l, least(runs, step, asked, p, open, new, own(step, asked, p, old, b, choices, fit, open, hj)))

def want_stays(ws: List<&2, V.Want>, +runs: Runs(), +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>,
  l: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs => V.Work.want(ws, i, over, world, x, parts, ones, fails, rs, glances))) -> Stays(i, names, over, qs, again, V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances)):
  match ws:
    case Nil{}:
      l(runs)
    case Con{V.Want{+ks, +step}, +rest}:
      +all : List<&2, V.Want> = Con{V.Want{ks, step}, rest}
      +n = Nat.max(step, V.Wants.step(rest))
      +j0 = V.Job.of(V.Wants.names(all), n, i, x, parts, ones)
      job_stays(V.Job.pick(j0, u => V.Wants.plain(all, over), ks, n, i, x, parts, ones), runs, n, i, names, over, qs, again, world, x, parts, ones, fails, glances, l, pick_step(j0, u => V.Wants.plain(all, over), ks, n, i, x, parts, ones, {==}))

def then_stays(first: Bool, ws: List<&2, V.Want>, more: Unit -> List<&2, V.Want>, +runs: Runs(), +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>,
  l: Like(i, names, over, qs, again, world, x, parts, ones, fails, glances, rs => V.Work.then(first, ws, more, i, over, world, x, parts, ones, fails, rs, glances))) -> Stays(i, names, over, qs, again, V.Work.then(first, ws, more, i, over, world, x, parts, ones, fails, runs, glances)):
  match first:
    case True{}:
      want_stays(ws, runs, i, names, over, qs, again, world, x, parts, ones, fails, glances, l)
    case False{}:
      want_stays(more(Unit{}), runs, i, names, over, qs, again, world, x, parts, ones, fails, glances, l)

def of_stays(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Stays(i, names, over, qs, again, V.Work.of(t, i, names, over, qs, again)):
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances}:
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      then_stays(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), runs, i, names, over, qs, again, world, x, parts, ones, fails, glances, r => {==})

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
      %Equal.sym(Bool, fits(Unit{}), False{}, h) : {V.Stay.new(_, x, ks) == V.Stay.none{} : V.Stay}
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

def idle_all(b: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, -st: V.Stay, h: {V.Work.of(t, i, names, over, qs, again) == V.Work.idle{t} : V.Work}) -> {Pair.fst(V.Worked, V.Stay, V.Work.all(b, t, i, names, over, qs, again, fits, st)) == V.Worked{b, t} : V.Worked}:
  match b:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(V.Work, V.Worked, w => Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m, w, i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names)))), V.Work.of(t, i, names, over, qs, again), V.Work.idle{t}, h)

def wait_all(b: Nat, +t: V.Tried, +r: V.Run, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, st: V.Stay, h: {V.Work.of(V.Tried.wait(t, r), i, names, over, qs, again) == V.Work.run{t, r} : V.Work}, hn: Norm(fits, st)) ->
  {Pair.fst(V.Worked, V.Stay, V.Work.all(b, V.Tried.wait(t, r), i, names, over, qs, again, fits, st)) == Pair.fst(V.Worked, V.Stay, V.Work.go(b, V.Work.run{t, r}, i, names, over, qs, again, st)) : V.Worked}:
  match b:
    case 0n:
      {==}
    case 1n+(+m):
      %Equal.sym(V.Stay, V.Stay.or(fits, st, V.Tried.x(V.Tried.wait(t, r)), u => V.Asks.names(qs, names)), st, or_norm(fits, st, V.Tried.x(V.Tried.wait(t, r)), u => V.Asks.names(qs, names), hn)) :
        {Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m, V.Work.of(V.Tried.wait(t, r), i, names, over, qs, again), i, names, over, qs, again, _)) == Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m, V.Work.run{t, r}, i, names, over, qs, again, st)) : V.Worked}
      Equal.cong(V.Work, V.Worked, w => Pair.fst(V.Worked, V.Stay, V.Work.go(1n+m, w, i, names, over, qs, again, st)), V.Work.of(V.Tried.wait(t, r), i, names, over, qs, again), V.Work.run{t, r}, h)

def kept_cut(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +a: Nat, +b: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, -c: Cr.Core, hn: Norm(fits, V.Stay.kept{c, at}), ih: @w: V.Work -> @st: V.Stay -> Stays(i, names, over, qs, again, w) -> Norm(fits, st) -> Cut<i, names, over, qs, again, fits, b, V.Work.go(a, w, i, names, over, qs, again, st), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st)>) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)), V.Work.paid(V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, qs, again), w => st => V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st))>:
  match r:
    case (+bs, c2):
      ih(V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, qs, again), V.Stay.kept{c2, at}, of_stays(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, qs, again), Unit{})

def held_cut(held: Bool, +j: V.Job, +t: V.Tried, c: Cr.Core, +at: Nm.Trie<U32>, +a: Nat, +b: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, hn: Norm(fits, V.Stay.kept{c, at}), ih: @w: V.Work -> @st: V.Stay -> Stays(i, names, over, qs, again, w) -> Norm(fits, st) -> Cut<i, names, over, qs, again, fits, b, V.Work.go(a, w, i, names, over, qs, again, st), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st)>) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.ran(V.Job.held(held, j, t, c, at), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)), V.Work.paid(V.Work.ran(V.Job.held(held, j, t, c, at), i, names, over, qs, again), w => st => V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st))>:
  match held:
    case True{}:
      kept_cut(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at, a, b, i, names, over, qs, again, fits, c, hn, ih)
    case False{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.kept{c, at}, of_stays(V.Tried.run(j, t), i, names, over, qs, again), hn)

def ran_cut(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +a: Nat, +b: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, -fits: Unit -> Bool, hn: Norm(fits, st), ih: @w: V.Work -> @st: V.Stay -> Stays(i, names, over, qs, again, w) -> Norm(fits, st) -> Cut<i, names, over, qs, again, fits, b, V.Work.go(a, w, i, names, over, qs, again, st), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st)>) ->
  Cut<i, names, over, qs, again, fits, b, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)), V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(Nat.add(a, b), w, i, names, over, qs, again, st))>:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      held_cut(V.Names.held(V.Job.asked(j), at), j, t, c, at, a, b, i, names, over, qs, again, fits, hn, ih)
    case True{} V.Stay.none{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.none{}, of_stays(V.Tried.run(j, t), i, names, over, qs, again), hn)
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
      Cut.idle{a, t, st, go_idle(a, t, i, names, over, qs, again, st), Equal.cong(V.Worked & V.Stay, V.Worked, z => Pair.fst(V.Worked, V.Stay, z), V.Work.go(Nat.add(a, b), V.Work.idle{t}, i, names, over, qs, again, st), (V.Worked{Nat.add(a, b), t}, st), go_idle(Nat.add(a, b), t, i, names, over, qs, again, st)), idle_all(b, t, i, names, over, qs, again, fits, st, h)}
    case 0n V.Work.run{+t, V.Run{+j, +l}} h:
      Cut.wait{V.Tried.wait(t, V.Run{j, l}), st, {==}, wait_all(b, t, V.Run{j, l}, i, names, over, qs, again, fits, st, h(l, K.le.refl(l)), hn)}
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
    case 1n+(+a) V.Stay.kept{c, +at}:
      go_cut(1n+a, b, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, fits, V.Stay.kept{c, at}, of_stays(t, i, names, over, qs, again), Unit{})

def Worked.n(x: V.Worked) -> Nat:
  match x:
    case V.Worked{n, _}:
      n

def kept_least(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +a: Nat, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, ih: @w: V.Work -> @st: V.Stay -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m))) -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)))), m)):
  match r:
    case (+bs, c2):
      ih(V.Work.of(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, qs, again), V.Stay.kept{c2, at})

def held_least(held: Bool, +j: V.Job, +t: V.Tried, c: Cr.Core, +at: Nm.Trie<U32>, +a: Nat, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, ih: @w: V.Work -> @st: V.Stay -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m))) -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.held(held, j, t, c, at), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)))), m)):
  match held:
    case True{}:
      kept_least(V.Kept.job(V.Job.again(j, t), V.Tried.x(t), at, c), V.Job.again(j, t), t, at, a, m, i, names, over, qs, again, ih)
    case False{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.kept{c, at})

def ran_least(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +a: Nat, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, ih: @w: V.Work -> @st: V.Stay -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m))) -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), w => st => V.Work.go(a, w, i, names, over, qs, again, st)))), m)):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      held_least(V.Names.held(V.Job.asked(j), at), j, t, c, at, a, m, i, names, over, qs, again, ih)
    case True{} V.Stay.none{}:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), V.Stay.none{})
    case False{} st:
      ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st)

def pay_least(r: V.Run, +t: V.Tried, st: V.Stay, +a: Nat, +m: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, ih: @w: V.Work -> @st: V.Stay -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m))) -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.pay(r, t, i, names, over, qs, again, st), w => st => V.Work.go(a, w, i, names, over, qs, again, st)))), m)):
  match r:
    case V.Run{+j, 0n}:
      ran_least(V.Job.stays(j), j, t, st, a, m, i, names, over, qs, again, ih)
    case V.Run{+j, 1n}:
      ran_least(V.Job.stays(j), j, t, st, a, m, i, names, over, qs, again, ih)
    case V.Run{+j, 1n+(1n+(+l))}:
      ih(V.Work.run{t, V.Run{j, 1n+l}}, st)

# m: a bound of a
def go_least(+a: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, +m: Nat, hm: Ctx.Is(Nat.is_le(a, m))) -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.go(a, w, i, names, over, qs, again, st))), m)):
  match a w:
    case +a V.Work.idle{+t}:
      %Equal.sym(V.Worked & V.Stay, V.Work.go(a, V.Work.idle{t}, i, names, over, qs, again, st), (V.Worked{a, t}, st), go_idle(a, t, i, names, over, qs, again, st)) : Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, _)), m))
      hm
    case 0n V.Work.run{t, r}:
      K.le.of_zero(m)
    case 1n+(+a) V.Work.run{+t, +r}:
      pay_least(r, t, st, a, m, i, names, over, qs, again, +w => st => go_least(a, w, i, names, over, qs, again, st, m, K.le.trans(a, 1n+a, m, K.le.succ(a, a, K.le.refl(a)), hm)))

# no more is left than there was
def all_least(a: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay) -> Ctx.Is(Nat.is_le(Worked.n(Pair.fst(V.Worked, V.Stay, V.Work.all(a, t, i, names, over, qs, again, fits, st))), a)):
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

def work_more(+n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, st: V.Stay, h: W.Work.Ok(i, w), hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, G.Work.t(w)), go: Runs.tell(n, i, names, over, qs)) -> Tells(n, w, i, names, over, qs, st):
  match w h:
    case V.Work.idle{+t} _:
      %Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, False{}, st), (V.Worked{n, t}, st), go_idle(n, t, i, names, over, qs, False{}, st)) : G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, _)), At(n, V.Work.idle{t}, i, names, over, qs, True{}, st)>
      %Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, True{}, st), (V.Worked{n, t}, st), go_idle(n, t, i, names, over, qs, True{}, st)) : G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, _))>
      G.same(t)
    case V.Work.run{+t, +r} h:
      go(r, t, st, h, hs, sf, ew)

def idle_more(+n: Nat, +t: V.Tried, +w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, st: V.Stay, g: G.Grows<t, G.Work.t(w)>, h: W.Work.Ok(i, w), hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, G.Work.t(w))) -> G.Grows<At(n, V.Work.idle{t}, i, names, over, qs, False{}, st), At(n, w, i, names, over, qs, True{}, st)>:
  %Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, False{}, st), (V.Worked{n, t}, st), go_idle(n, t, i, names, over, qs, False{}, st)) : G.Grows<G.Worked.t(Pair.fst(V.Worked, V.Stay, _)), At(n, w, i, names, over, qs, True{}, st)>
  Wd.go_by(n, w, i, names, over, qs, True{}, st, h, hs, sf, ew, y => G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))>, y => _ => g2 => _ => G.then(t, G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, y)), g, g2))

def then_more(+n: Nat, ws: List<&2, V.Want>, more: Unit -> List<&2, V.Want>, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: Runs(), +glances: Nm.Trie<V.Glance>, st: V.Stay,
  +h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>, hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, V.Tried{world, x, parts, ones, fails, runs, glances}), go: Runs.tell(n, i, names, over, qs)) ->
  G.Grows<At(n, V.Work.then(Bool.or(V.Wants.any(ws), True{}), ws, more, i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, False{}, st), At(n, V.Work.then(Bool.or(V.Wants.any(ws), False{}), ws, more, i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, True{}, st)>:
  match ws:
    case Nil{}:
      +ms = more(Unit{})
      +w = V.Work.want(ms, i, over, world, x, parts, ones, fails, runs, glances)
      +t = {V.Tried{world, x, parts, ones, fails, runs, glances} : V.Tried}
      idle_more(n, t, w, i, names, over, qs, st, G.want(ms, i, over, world, x, parts, ones, fails, runs, glances), W.want(ms, i, over, world, x, parts, ones, fails, runs, glances, h), hs, sf,
        Wd.grows_world(t, G.Work.t(w), i, G.want(ms, i, over, world, x, parts, ones, fails, runs, glances), ew))
    case Con{+w0, +rest}:
      +w = V.Work.want(Con{w0, rest}, i, over, world, x, parts, ones, fails, runs, glances)
      work_more(n, w, i, names, over, qs, st, W.want(Con{w0, rest}, i, over, world, x, parts, ones, fails, runs, glances, h), hs, sf,
        Wd.grows_world(V.Tried{world, x, parts, ones, fails, runs, glances}, G.Work.t(w), i, G.want(Con{w0, rest}, i, over, world, x, parts, ones, fails, runs, glances), ew), go)

def of_more(+n: Nat, t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, st: V.Stay, h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t), go: Runs.tell(n, i, names, over, qs)) ->
  G.Grows<At(n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}, st), At(n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{}, st)>:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      then_more(n, V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over), u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, names, over, qs, world, x, parts, ones, fails, runs, glances, st, h, hs, sf, ew, go)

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

def or_more(+n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, -r: V.Stay, o: St.Or.Is<i, r>, h: Sp.Tried.Ok(i, t), +ew: Wd.World.Is(i, t)) ->
  G.Grows<At(n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}, r), At(n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{}, r)>:
  match o:
    case St.Or.Is{st, e, hs, +sf}:
      %Equal.sym(V.Stay, r, st, e) : G.Grows<At(n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}, _), At(n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{}, _)>
      of_more(n, t, i, names, over, qs, st, h, hs, sf, ew, r => u => st => h => hs => sf => ew => go_more(n, r, u, i, names, over, qs, st, h, hs, sf, ew))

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
        hs2 => sf => or_more(1n+n, t, i, names, over, qs, V.Stay.or(fits, st, V.Tried.x(t), u => ks),
          St.or_is(fits, st, V.Tried.x(t), u => ks, i, u => St.fresh_part(V.Tried.x(t), ks, i, Wd.shelf_for(t, i, h, ew), Equal.trans(Bool, fi, fits(Unit{}), True{}, Equal.sym(Bool, fits(Unit{}), fi, hf), u)), hs2, hf, sf), h, ew))
