import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/divide.bend as Dv
import ../../impl.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../ones.bend as O
import ../rest.bend as Y
import ./solver_grow.bend as G
import ./solver_work.bend as W

# The work of the core over a page break
# ======================================
#
# Work.all with a + b units leaves what it leaves with a units and then with b units. The run that is not paid whole
# waits, and the next page takes it again.

def Name() -> Data:
  List<&2, Word(8n)>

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

def left_if(b: Bool, +x: V.Run, +xs: Runs(), +z: V.Taken, +y: Nat, hx: Is(b) -> Is(Nat.is_le(y, V.Run.left(x))), hz: Is(Nat.is_le(y, V.Run.left(V.Taken.r(z))))) -> Is(Nat.is_le(y, V.Run.left(V.Taken.r(V.Taken.if(b, x, xs, z))))):
  match b z:
    case True{} z:
      hx({==})
    case False{} V.Taken{s, more}:
      hz

# what is not less has as much left, when it serves
def not_less(s: Bool, l: Bool, +x: Nat, +y: Nat, el: {Nat.is_le(x, y) == l : Bool}, h: {Bool.and(s, l) == False{} : Bool}, hs: Is(s)) -> Is(Nat.is_le(y, x)):
  match s l:
    case True{} True{}:
      K.ft(Is(Nat.is_le(y, x)), h)
    case True{} False{}:
      Dv.le.other(x, y, el)
    case False{} _:
      K.ff(Is(Nat.is_le(y, x)), hs)

def least_step(l: Bool, +x: V.Run, +xs: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, +r: V.Run, +rest: Runs(), +e: {V.Runs.take(xs, step, ks, c, open, new) == V.Taken{r, rest} : V.Taken},
  +el: {V.Run.is_less(x, step, ks, c, open, V.Run.left(r)) == l : Bool}, s: Serves(r, step, ks, c, open), m: Is(Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))))) ->
  Least<V.Taken.if(l, x, xs, V.Taken{r, rest}), step, ks, c, open, new>:
  match l:
    case True{}:
      Least{x, xs, {==}, and_l(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), el),
        (%Equal.sym(V.Taken, V.Runs.take(xs, step, ks, c, open, new), V.Taken{r, rest}, e) : Is(Nat.is_le(V.Run.left(x), V.Run.left(V.Taken.r(_)))); and_r(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), el))}
    case False{}:
      +z = V.Runs.take(rest, step, ks, c, open, new)
      Least{r, Con{x, rest}, {==}, s,
        left_if(V.Run.is_less(x, step, ks, c, open, V.Run.left(V.Taken.r(z))), x, rest, z, V.Run.left(r),
          h => not_less(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(r)), V.Run.left(x), V.Run.left(r), {==}, el, and_l(V.Run.serves(x, step, ks, c, open), Nat.is_le(V.Run.left(x), V.Run.left(V.Taken.r(z))), h)), m)}

def least_con(+x: V.Run, +xs: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, h: Least<V.Runs.take(xs, step, ks, c, open, new), step, ks, c, open, new>) -> Least<V.Runs.take(Con{x, xs}, step, ks, c, open, new), step, ks, c, open, new>:
  match h:
    case Least{+r, +rest, +e, s, m}:
      %Equal.sym(V.Taken, V.Runs.take(xs, step, ks, c, open, new), V.Taken{r, rest}, e) : Least<V.Taken.if(V.Run.is_less(x, step, ks, c, open, V.Run.left(V.Taken.r(_))), x, xs, _), step, ks, c, open, new>
      least_step(V.Run.is_less(x, step, ks, c, open, V.Run.left(r)), x, xs, step, ks, c, open, new, r, rest, e, {==}, s, m)

def least(runs: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, hs: Serves(new, step, ks, c, open)) -> Least<V.Runs.take(runs, step, ks, c, open, new), step, ks, c, open, new>:
  match runs:
    case Nil{}:
      Least{new, Nil{}, {==}, hs, K.le.refl(V.Run.left(new))}
    case Con{+x, +xs}:
      least_con(x, xs, step, ks, c, open, new, least(xs, step, ks, c, open, new, hs))

# the run that is taken stays the one, whatever is paid of it
def taken_again(j: V.Job, +l0: Nat, +l: Nat, +rest: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, hl: Is(Nat.is_le(l, l0)), s: Serves(V.Run{j, l0}, step, ks, c, open), m: Is(Nat.is_le(l0, V.Run.left(V.Taken.r(V.Runs.take(rest, step, ks, c, open, new)))))) ->
  {V.Runs.take(Con{V.Run{j, l}, rest}, step, ks, c, open, new) == V.Taken{V.Run{j, l}, rest} : V.Taken}:
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +r : V.Run = V.Run{V.Job{asked, p, old, b, choices, fit}, l}
      +z = V.Runs.take(rest, step, ks, c, open, new)
      %Equal.sym(Bool, V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(z))), True{}, both(V.Run.serves(r, step, ks, c, open), Nat.is_le(l, V.Run.left(V.Taken.r(z))), s, K.le.trans(l, l0, V.Run.left(V.Taken.r(z)), hl, m))) :
        {V.Taken.if(_, r, rest, z) == V.Taken{r, rest} : V.Taken}
      {==}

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
  both(Nat.is_le(step, b), V.Job.serves(V.Job{asked, p, old, b, choices, fit}, asked, p, open),
    (%Equal.sym(Nat, b, step, eb) : Is(Nat.is_le(step, _)); K.le.refl(step)),
    (%Equal.sym(Bool, V.Names.same(asked, asked), True{}, names_same(asked)) : Is(Bool.or(_, Bool.and(fit, Bool.and(Y.Names.in(asked, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(p, open)))))); {==}))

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
      fit_step(V.Job.of(Con{k, ks}, step, i, x, ps, ones), first, step, i, x, ps, ones, {==})
    case Nil{}:
      fit_step(j, first, step, i, x, ps, ones, h)

def pick_step(j: V.Job, plain: Unit -> Names(), +first: Names(), +step: Nat, +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +ones: Nm.Trie<O.One>, h: {Job.step(j) == step : Nat}) -> {Job.step(V.Job.pick(j, plain, first, step, i, x, ps, ones)) == step : Nat}:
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
      @+l: Nat -> Is(Nat.is_le(l, l0)) -> {V.Work.of(V.Tried.wait(t, V.Run{j, l}), i, names, over, qs, again) == V.Work.run{t, V.Run{j, l}} : V.Work}

# what the work is with other runs that wait
def Like(+i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>, -F: Runs() -> V.Work) -> Type:
  @-runs: Runs() -> {V.Work.of(V.Tried{world, x, parts, ones, fails, runs, glances}, i, names, over, qs, again) == F(runs) : V.Work}

def job_least(-t: V.Taken, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +glances: Nm.Trie<V.Glance>,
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
      +ws = V.Wants.of(qs, names, False{}, x, parts, fails, Sl.Instance.open(i), over)
      then_stays(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, u => V.Wants.of(qs, names, True{}, x, parts, fails, Sl.Instance.open(i), over), runs, i, names, over, qs, again, world, x, parts, ones, fails, glances, r => {==})

def pay_stays(j: V.Job, l: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, h: Stays(i, names, over, qs, again, V.Work.run{t, V.Run{j, l}})) -> Stays(i, names, over, qs, again, V.Work.pay(V.Run{j, l}, t, i, names, over, qs, again)):
  match l:
    case 0n:
      of_stays(V.Tried.run(j, t), i, names, over, qs, again)
    case 1n:
      of_stays(V.Tried.run(j, t), i, names, over, qs, again)
    case 1n+(1n+(+l)):
      +n => hn => h(n, K.le.trans(n, 1n+l, 2n+l, hn, K.le.succ(l, l, K.le.refl(l))))

# Two pages, and one
# ------------------

# x: what the first page leaves. y: what one page with all the fuel leaves. b: the fuel of the second page
type Cut<-i: S.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, S.Question>, -again: Bool, -b: Nat, -x: V.Worked, -y: V.Worked> is Data:
  Cut.idle{n: Nat, t: V.Tried, ex: {x == V.Worked{n, t} : V.Worked}, ey: {y == V.Worked{Nat.add(n, b), t} : V.Worked}, et: {V.Work.all(b, t, i, names, over, qs, again) == V.Worked{b, t} : V.Worked}}
  Cut.wait{t: V.Tried, ex: {x == V.Worked{0n, t} : V.Worked}, ey: {V.Work.all(b, t, i, names, over, qs, again) == y : V.Worked}}

def go_idle(n: Nat, -t: V.Tried, -i: S.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, S.Question>, -again: Bool) -> {V.Work.go(n, V.Work.idle{t}, i, names, over, qs, again) == V.Worked{n, t} : V.Worked}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def idle_all(b: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, h: {V.Work.of(t, i, names, over, qs, again) == V.Work.idle{t} : V.Work}) -> {V.Work.all(b, t, i, names, over, qs, again) == V.Worked{b, t} : V.Worked}:
  match b:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(V.Work, V.Worked, w => V.Work.go(1n+m, w, i, names, over, qs, again), V.Work.of(t, i, names, over, qs, again), V.Work.idle{t}, h)

def wait_all(b: Nat, +t: V.Tried, +r: V.Run, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, h: {V.Work.of(V.Tried.wait(t, r), i, names, over, qs, again) == V.Work.run{t, r} : V.Work}) ->
  {V.Work.all(b, V.Tried.wait(t, r), i, names, over, qs, again) == V.Work.go(b, V.Work.run{t, r}, i, names, over, qs, again) : V.Worked}:
  match b:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(V.Work, V.Worked, w => V.Work.go(1n+m, w, i, names, over, qs, again), V.Work.of(V.Tried.wait(t, r), i, names, over, qs, again), V.Work.run{t, r}, h)

def go_cut(a: Nat, +b: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, h: Stays(i, names, over, qs, again, w)) ->
  Cut<i, names, over, qs, again, b, V.Work.go(a, w, i, names, over, qs, again), V.Work.go(Nat.add(a, b), w, i, names, over, qs, again)>:
  match a w h:
    case +a V.Work.idle{+t} h:
      Cut.idle{a, t, go_idle(a, t, i, names, over, qs, again), go_idle(Nat.add(a, b), t, i, names, over, qs, again), idle_all(b, t, i, names, over, qs, again, h)}
    case 0n V.Work.run{+t, V.Run{+j, +l}} h:
      Cut.wait{V.Tried.wait(t, V.Run{j, l}), {==}, wait_all(b, t, V.Run{j, l}, i, names, over, qs, again, h(l, K.le.refl(l)))}
    case 1n+a V.Work.run{+t, V.Run{+j, +l}} h:
      go_cut(a, b, V.Work.pay(V.Run{j, l}, t, i, names, over, qs, again), i, names, over, qs, again, pay_stays(j, l, t, i, names, over, qs, again, h))

def all_cut(a: Nat, +b: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) ->
  Cut<i, names, over, qs, again, b, V.Work.all(a, t, i, names, over, qs, again), V.Work.all(Nat.add(a, b), t, i, names, over, qs, again)>:
  match a:
    case 0n:
      Cut.wait{t, {==}, {==}}
    case 1n+(+a):
      go_cut(1n+a, b, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, of_stays(t, i, names, over, qs, again))

def Worked.n(x: V.Worked) -> Nat:
  match x:
    case V.Worked{n, _}:
      n

def go_least(a: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Is(Nat.is_le(Worked.n(V.Work.go(a, w, i, names, over, qs, again)), a)):
  match a w:
    case +a V.Work.idle{+t}:
      %Equal.sym(V.Worked, V.Work.go(a, V.Work.idle{t}, i, names, over, qs, again), V.Worked{a, t}, go_idle(a, t, i, names, over, qs, again)) : Is(Nat.is_le(Worked.n(_), a))
      K.le.refl(a)
    case 0n V.Work.run{t, r}:
      {==}
    case 1n+(+a) V.Work.run{+t, +r}:
      +w = V.Work.pay(r, t, i, names, over, qs, again)
      K.le.succ(Worked.n(V.Work.go(a, w, i, names, over, qs, again)), a, go_least(a, w, i, names, over, qs, again))

# no more is left than there was
def all_least(a: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Is(Nat.is_le(Worked.n(V.Work.all(a, t, i, names, over, qs, again)), a)):
  match a:
    case 0n:
      {==}
    case 1n+(+a):
      go_least(1n+a, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again)

# After the first page
# --------------------
#
# When each question had an answer, the core can get larger sizes too. That tells more, and nothing less.

def At(n: Nat, w: V.Work, i: S.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, S.Question>, again: Bool) -> V.Tried:
  G.Worked.t(V.Work.go(n, w, i, names, over, qs, again))

# the page with larger sizes tells at least as much
def Tells(+n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>) -> Type:
  +w = w
  G.Grows<At(n, w, i, names, over, qs, False{}), At(n, w, i, names, over, qs, True{})>

def Runs.tell(+n: Nat, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>) -> Type:
  @r: V.Run -> @u: V.Tried -> W.Work.Ok(i, V.Work.run{u, r}) -> Tells(n, V.Work.run{u, r}, i, names, over, qs)

def work_more(+n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, h: W.Work.Ok(i, w), go: Runs.tell(n, i, names, over, qs)) -> Tells(n, w, i, names, over, qs):
  match w h:
    case V.Work.idle{+t} _:
      %Equal.sym(V.Worked, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, False{}), V.Worked{n, t}, go_idle(n, t, i, names, over, qs, False{})) : G.Grows<G.Worked.t(_), At(n, V.Work.idle{t}, i, names, over, qs, True{})>
      %Equal.sym(V.Worked, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, True{}), V.Worked{n, t}, go_idle(n, t, i, names, over, qs, True{})) : G.Grows<t, G.Worked.t(_)>
      G.same(t)
    case V.Work.run{+t, +r} h:
      go(r, t, h)

def idle_more(+n: Nat, +t: V.Tried, +w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, g: G.Grows<t, G.Work.t(w)>, h: W.Work.Ok(i, w)) -> G.Grows<At(n, V.Work.idle{t}, i, names, over, qs, False{}), At(n, w, i, names, over, qs, True{})>:
  %Equal.sym(V.Worked, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, False{}), V.Worked{n, t}, go_idle(n, t, i, names, over, qs, False{})) : G.Grows<G.Worked.t(_), At(n, w, i, names, over, qs, True{})>
  G.then(t, G.Work.t(w), At(n, w, i, names, over, qs, True{}), g, G.go(n, w, i, names, over, qs, True{}, h))

def then_more(+n: Nat, ws: List<&2, V.Want>, more: Unit -> List<&2, V.Want>, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, +runs: Runs(), +glances: Nm.Trie<V.Glance>,
  h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>, go: Runs.tell(n, i, names, over, qs)) ->
  G.Grows<At(n, V.Work.then(Bool.or(V.Wants.any(ws), True{}), ws, more, i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, False{}), At(n, V.Work.then(Bool.or(V.Wants.any(ws), False{}), ws, more, i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, True{})>:
  match ws:
    case Nil{}:
      +ms = more(Unit{})
      idle_more(n, V.Tried{world, x, parts, ones, fails, runs, glances}, V.Work.want(ms, i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, G.want(ms, i, over, world, x, parts, ones, fails, runs, glances), W.want(ms, i, over, world, x, parts, ones, fails, runs, glances, h))
    case Con{+w, +rest}:
      work_more(n, V.Work.want(Con{w, rest}, i, over, world, x, parts, ones, fails, runs, glances), i, names, over, qs, W.want(Con{w, rest}, i, over, world, x, parts, ones, fails, runs, glances, h), go)

def of_more(+n: Nat, t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, h: Sp.Tried.Ok(i, t), go: Runs.tell(n, i, names, over, qs)) ->
  G.Grows<At(n, V.Work.of(t, i, names, over, qs, False{}), i, names, over, qs, False{}), At(n, V.Work.of(t, i, names, over, qs, True{}), i, names, over, qs, True{})>:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      then_more(n, V.Wants.of(qs, names, False{}, x, parts, fails, Sl.Instance.open(i), over), u => V.Wants.of(qs, names, True{}, x, parts, fails, Sl.Instance.open(i), over), i, names, over, qs, world, x, parts, ones, fails, runs, glances, h, go)

def go_more(n: Nat, r: V.Run, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, h: W.Work.Ok(i, V.Work.run{t, r})) -> Tells(n, V.Work.run{t, r}, i, names, over, qs):
  match n r h:
    case 0n +r _:
      G.same(V.Tried.wait(t, r))
    case 1n+n V.Run{+j, 1n+(1n+(+l))} Sp.And{ht, hr}:
      go_more(n, V.Run{j, 1n+l}, t, i, names, over, qs, W.pay(V.Run{j, 2n+l}, t, i, names, over, qs, False{}, ht, hr))
    case 1n+(+n) V.Run{+j, 1n} Sp.And{ht, Sp.And{hj, _}}:
      of_more(n, V.Tried.run(j, t), i, names, over, qs, W.run_ok(j, i, t, hj, ht), r => +u => k => go_more(n, r, u, i, names, over, qs, k))
    case 1n+(+n) V.Run{+j, 0n} Sp.And{ht, Sp.And{hj, _}}:
      of_more(n, V.Tried.run(j, t), i, names, over, qs, W.run_ok(j, i, t, hj, ht), r => +u => k => go_more(n, r, u, i, names, over, qs, k))

def all_more(n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, h: Sp.Tried.Ok(i, t)) -> G.Grows<G.Worked.t(V.Work.all(n, t, i, names, over, qs, False{})), G.Worked.t(V.Work.all(n, t, i, names, over, qs, True{}))>:
  match n:
    case 0n:
      G.same(t)
    case 1n+(+n):
      of_more(1n+n, t, i, names, over, qs, h, r => +u => k => go_more(1n+n, r, u, i, names, over, qs, k))
