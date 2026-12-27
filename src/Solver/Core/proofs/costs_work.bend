import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/valid.bend as Va
import ../../spec.bend as S
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./costs_want.bend as Wa
import ./solver_break.bend as Br
import ./solver_every.bend as E
import ./solver_letters.bend as Le

# The price of a question, and what its work does with fuel
# =========================================================
#
# When no run told of the question, its next run is the one that the fuel hint gives the price of. With so much fuel the
# run is paid, and then something is known. With less, the run waits, and the price is less by what was paid.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Runs() -> Data:
  List<&2, V.Run>

def Blank(+ks: Names(), +open: Names(), t: V.Tried) -> Data:
  match t:
    case V.Tried{_, x, ps, os, fs, _, _}:
      Wa.Blank<x, ps, os, fs, ks, open>

def Marked(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, t: V.Tried) -> Data:
  Wa.Marked(ks, V.Tried.x(t), open, over)

def Own(+x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +ks: Names()) -> Nat:
  +c = V.Names.part(ks, x)
  U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, os, c)))

# what is left of the run that the question gets
def Price(+ks: Names(), +open: Names(), t: V.Tried) -> Nat:
  match t:
    case V.Tried{_, +x, +ps, +os, _, rs, _}:
      V.Runs.least(rs, 0n, ks, V.Names.part(ks, x), open, Own(x, ps, os, ks))

def New(+i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +ks: Names()) -> V.Run:
  V.Run.of(V.Job.of(ks, 0n, i, x, ps, os))

# The run that is taken is the one with the least
# -----------------------------------------------

def left_if(b: Bool, +r: V.Run, -rest: Runs(), +x: V.Taken) -> {V.Run.left(V.Taken.r(V.Taken.if(b, r, rest, x))) == V.Nat.if(b, V.Run.left(r), V.Run.left(V.Taken.r(x))) : Nat}:
  match b x:
    case True{} V.Taken{_, _}:
      {==}
    case False{} V.Taken{_, _}:
      {==}

def left_is(rs: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run) -> {V.Run.left(V.Taken.r(V.Runs.take(rs, step, ks, c, open, new))) == V.Runs.least(rs, step, ks, c, open, V.Run.left(new)) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +x = V.Runs.take(rest, step, ks, c, open, new)
      +l = V.Runs.least(rest, step, ks, c, open, V.Run.left(new))
      %left_is(rest, step, ks, c, open, new) : {V.Run.left(V.Taken.r(V.Taken.if(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(x))), r, rest, x))) == V.Nat.if(V.Run.is_less(r, step, ks, c, open, _), V.Run.left(r), _) : Nat}
      left_if(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(x))), r, rest, x)

def new_left(+i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +ks: Names()) -> {V.Run.left(New(i, x, ps, os, ks)) == Own(x, ps, os, ks) : Nat}:
  +c = V.Names.part(ks, x)
  Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(0, V.Part.units(c, V.Part.known(0n, ps, os, c))), V.Part.units(c, V.Part.known(0n, ps, os, c)), Le.add_none(V.Part.units(c, V.Part.known(0n, ps, os, c))))

# The run of the question
# -----------------------

def Serves(+ks: Names(), +open: Names(), x: Sh.Shelf, r: V.Run) -> Data:
  Br.Serves(r, 0n, ks, V.Names.part(ks, x), open)

# w: the work is to pay the run r. No other run has less left
type Pays<-w: V.Work, -t: V.Tried, -i: S.Instance, -ks: Names()> is Data:
  Pays{j: V.Job, left: Nat, rest: Runs(), e: {w == V.Work.run{Go.Runs(t, rest), V.Run{j, left}} : V.Work}, el: {left == Price(ks, Sl.Instance.open(i), t) : Nat},
    s: Serves(ks, Sl.Instance.open(i), V.Tried.x(t), V.Run{j, left}),
    m: Go.Le(left, Price(ks, Sl.Instance.open(i), Go.Runs(t, rest))),
    fit: Go.Fit(V.Tried.x(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i), 0n, V.Run{j, left})}

def price_runs(t: V.Tried, -ks: Names(), -open: Names(), -j: V.Job, -l: Nat, -rest: Runs()) -> {V.Tried.wait(Go.Runs(t, rest), V.Run{j, l}) == Go.Runs(t, Con{V.Run{j, l}, rest}) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def serves_any(j: V.Job, -a: Nat, -b: Nat, -ks: Names(), -c: V.Part, -open: Names(), h: Br.Serves(V.Run{j, a}, 0n, ks, c, open)) -> Br.Serves(V.Run{j, b}, 0n, ks, c, open):
  match j:
    case V.Job{_, _, _, _, _, _}:
      h

def less_is(-r: V.Run, sv: Bool, le: Bool, +l: Nat, -p: Nat, hs: {sv == True{} : Bool}, hl: {le == True{} : Bool}) -> {V.Nat.if(Bool.and(sv, le), l, p) == l : Nat}:
  match sv le:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({p == l : Nat}, hl)
    case False{} _:
      K.ff({p == l : Nat}, hs)

# when l of the run is left, that is the price
def price_wait(t: V.Tried, +ks: Names(), +open: Names(), +j: V.Job, +left: Nat, +l: Nat, +rest: Runs(), hs: Serves(ks, open, V.Tried.x(t), V.Run{j, left}), hl: Go.Le(l, left), hm: Go.Le(left, Price(ks, open, Go.Runs(t, rest)))) ->
  {Price(ks, open, Go.Runs(t, Con{V.Run{j, l}, rest})) == l : Nat}:
  match t:
    case V.Tried{_, +x, +ps, +os, _, _, _}:
      +c = V.Names.part(ks, x)
      +p = V.Runs.least(rest, 0n, ks, c, open, Own(x, ps, os, ks))
      less_is(V.Run{j, l}, V.Run.serves(V.Run{j, l}, 0n, ks, c, open), Nat.is_le(l, p), l, p, serves_any(j, left, l, ks, c, open, hs), K.le.trans(l, left, p, hl, hm))

def leasts(rs: Runs(), +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +ks: Names()) ->
  {V.Run.left(V.Taken.r(V.Runs.take(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks)))) == V.Runs.least(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), Own(x, ps, os, ks)) : Nat}:
  +rs = rs
  %new_left(i, x, ps, os, ks) : {V.Run.left(V.Taken.r(V.Runs.take(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks)))) == V.Runs.least(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), _) : Nat}
  left_is(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks))

def pays_of(-t0: V.Taken, +i: S.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Go.Fs(), +rs: Runs(), +g: Nm.Trie<V.Glance>, +ks: Names(),
  et: {t0 == V.Runs.take(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks)) : V.Taken}, l: Br.Least<t0, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks)>, f: Go.Good(x, ks, V.Names.part(ks, x), Sl.Instance.open(i), 0n, t0)) ->
  Pays<V.Work.taken(t0, w, x, ps, os, fs, g), Go.Tr(w, x, ps, os, fs, rs, g), i, ks>:
  match l:
    case Br.Least{V.Run{+j, +left}, +rest, +e, +s, +m}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +new = New(i, x, ps, os, ks)
      +own = Own(x, ps, os, ks)
      +take = V.Runs.take(rs, 0n, ks, c, open, new)
      +el = Equal.trans(Nat, left, V.Run.left(V.Taken.r(take)), V.Runs.least(rs, 0n, ks, c, open, own),
        Equal.cong(V.Taken, Nat, y => V.Run.left(V.Taken.r(y)), V.Taken{V.Run{j, left}, rest}, take, Equal.trans(V.Taken, V.Taken{V.Run{j, left}, rest}, t0, take, Equal.sym(V.Taken, t0, V.Taken{V.Run{j, left}, rest}, e), et)), leasts(rs, i, x, ps, os, ks))
      Pays{j, left, rest, Equal.cong(V.Taken, V.Work, y => V.Work.taken(y, w, x, ps, os, fs, g), t0, V.Taken{V.Run{j, left}, rest}, e), el, s,
        (%leasts(rest, i, x, ps, os, ks) : Go.Le(left, _); m), (%e : Go.Good(x, ks, c, open, 0n, _); f)}

# one want
def want_pays(i: S.Instance, +over: Nm.Trie<Bool>, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Go.Fs(), +rs: Runs(), +g: Nm.Trie<V.Glance>, +ks: Names(), hs: Sp.Every(V.Run, rs, r => Go.Waits(x, r))) ->
  Pays<V.Work.want([V.Want{ks, 0n}], i, over, w, x, ps, os, fs, rs, g), Go.Tr(w, x, ps, os, fs, rs, g), i, ks>:
  match i:
    case S.Instance{+book, +open}:
      +ii = {S.Instance{book, open} : S.Instance}
      +ws = {[V.Want{ks, 0n}] : List<&2, V.Want>}
      +c = V.Names.part(ks, x)
      +new = New(ii, x, ps, os, ks)
      %Equal.sym(Names(), List.append(&2, List<&2, Word(8n)>, ks, Nil{}), ks, Go.app_nil(ks)) :
        Pays<V.Work.taken(V.Runs.best(rs, 0n, V.Job.pick(V.Job.of(_, 0n, ii, x, ps, os), u => V.Wants.plain(ws, over), ks, 0n, ii, x, ps, os), open), w, x, ps, os, fs, g), Go.Tr(w, x, ps, os, fs, rs, g), ii, ks>
      %Equal.sym(V.Job, V.Job.pick(V.Job.of(ks, 0n, ii, x, ps, os), u => V.Wants.plain(ws, over), ks, 0n, ii, x, ps, os), V.Job.of(ks, 0n, ii, x, ps, os),
          Go.pick_same(V.Job.of(ks, 0n, ii, x, ps, os), u => V.Wants.plain(ws, over), ks, 0n, ii, x, ps, os, {==}, Go.plain_if(Y.Names.meet(ks, over), ks))) :
        Pays<V.Work.taken(V.Runs.best(rs, 0n, _, open), w, x, ps, os, fs, g), Go.Tr(w, x, ps, os, fs, rs, g), ii, ks>
      pays_of(V.Runs.take(rs, 0n, ks, c, open, new), ii, w, x, ps, os, fs, rs, g, ks, {==},
        Br.least(rs, 0n, ks, c, open, new, Go.run_same(V.Job.of(ks, 0n, ii, x, ps, os), V.Job.units(V.Job.of(ks, 0n, ii, x, ps, os)), ks, 0n, c, open, Go.same_refl(ks), {==})),
        Go.take_good(rs, x, ks, c, open, 0n, new, hs, Go.new_fit(ks, 0n, ii, x, ps, os, open)))

# the work of a page that asks for no more than each question needs
def pays(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), b: Blank(ks, Sl.Instance.open(i), t), hm: Marked(ks, Sl.Instance.open(i), over, t), hs: Go.Rests(t)) -> Pays<Go.Wo(t, i, names, over, q, False{}), t, i, ks>:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +open = Sl.Instance.open(i)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), [V.Want{ks, 0n}],
          Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), Go.Wanted(False{}, x, ps, os, fs, ks, open, over), [V.Want{ks, 0n}], Go.wanted_is(False{}, i, names, over, q, False{}, x, ps, os, fs, ks, ea), Wa.wanted(x, ps, os, fs, ks, open, over, hm, b))) :
        Pays<V.Work.then(Bool.or(V.Wants.any(_), True{}), _, u => V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g), Go.Tr(w, x, ps, os, fs, rs, g), i, ks>
      want_pays(i, over, w, x, ps, os, fs, rs, g, ks, hs)

# So much is paid
# ---------------

def ends_paid(+n: Nat, +j: V.Job, +left: Nat, +t: V.Tried, +t2: V.Tried, +et: {V.Tried.x(t2) == V.Tried.x(t) : Sh.Shelf}, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), hn: Go.Le(1n, n), hl: Go.Le(left, n),
  +hk: Go.Part.held(ks, V.Tried.x(t)), fit: Go.Fit(V.Tried.x(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i), 0n, V.Run{j, left}), st: V.Stay) -> Go.After<ks, Sl.Instance.open(i), over, 0n, Go.Worked.t(Go.Go(n, V.Work.run{t2, V.Run{j, left}}, i, names, over, q, False{}, st))>:
  match fit:
    case Sp.And{Sp.And{Sp.And{+ep, _}, _}, +sv}:
      +x = V.Tried.x(t)
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +hs = E.And.r(Go.Le(0n, Go.Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, Go.serves_job(j, left, 0n, ks, c, open, sv))
      +ex = Equal.sym(Sh.Shelf, V.Tried.x(t2), V.Tried.x(t), et)
      Go.pay(n, left, j, t2, i, names, over, q, False{}, st, w => Go.After<ks, open, over, 0n, Go.Worked.t(w)>, hn, hl,
        m => Go.ran_after(V.Job.stays(j), j, t2, st, m, i, names, over, q, False{}, ks, ea, 0n,
          Go.Starts{
            (%ex : {V.Job.serves(j, ks, V.Names.part(ks, _), open) == True{} : Bool}; hs),
            K.le.of_zero(Go.Job.step(j)),
            (%ex : {Go.Job.part(j) == V.Names.part(Go.Job.asked(j), _) : V.Part}; ep),
            (%ex : {Y.Names.in(ks, V.Part.s(V.Names.part(ks, _))) == True{} : Bool}; hk), Go.serves_stays(j, left, 0n, ks, c, open, sv)}))

def paid(n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), +hk: Go.Part.held(ks, V.Tried.x(t)), hn: Go.Le(1n, n), hl: Go.Le(Price(ks, Sl.Instance.open(i), t), n), p: Pays<Go.Wo(t, i, names, over, q, False{}), t, i, ks>, +fits: Bool, st: V.Stay) ->
  Go.After<ks, Sl.Instance.open(i), over, 0n, Go.All(n, t, i, names, over, q, False{}, fits, st)>:
  match n p:
    case 0n _:
      K.ff(Go.After<ks, Sl.Instance.open(i), over, 0n, Go.All(0n, t, i, names, over, q, False{}, fits, st)>, hn)
    case 1n++m Pays{+j, +left, +rest, +e, +el, _, _, +fit}:
      %Equal.sym(V.Work, Go.Wo(t, i, names, over, q, False{}), V.Work.run{Go.Runs(t, rest), V.Run{j, left}}, e) : Go.After<ks, Sl.Instance.open(i), over, 0n, Go.Worked.t(Go.Go(1n+m, _, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t))))>
      ends_paid(1n+m, j, left, t, Go.Runs(t, rest), Go.runs_x(t, rest), i, names, over, q, ks, ea, hn, (%Equal.sym(Nat, left, Price(ks, Sl.Instance.open(i), t), el) : Go.Le(_, 1n+m); hl), hk, fit, V.Stay.or(fits, st, V.Tried.x(t)))

# A part of it is paid
# --------------------

def go_wait(p: Nat, +l: Nat, +j: V.Job, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, -st: V.Stay) -> {Go.Go(p, V.Work.run{t, V.Run{j, Nat.add(p, 1n+l)}}, i, names, over, q, False{}, st) == V.Worked{0n, V.Tried.wait(t, V.Run{j, 1n+l})} : V.Worked}:
  match p:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+(1n++m):
      go_wait(1n+m, l, j, t, i, names, over, q, st)

# u is t with other runs, and l is the price
type Less<-u: V.Tried, -t: V.Tried, -ks: Names(), -open: Names(), -l: Nat> is Data:
  Less{rest: Runs(), e: {u == Go.Runs(t, rest) : V.Tried}, ep: {Price(ks, open, Go.Runs(t, rest)) == l : Nat}}

def Runs.of(t: V.Tried) -> Runs():
  match t:
    case V.Tried{_, _, _, _, _, rs, _}:
      rs

def runs_self(t: V.Tried) -> {t == Go.Runs(t, Runs.of(t)) : V.Tried}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def add_le(p: Nat, +l: Nat) -> Go.Le(l, Nat.add(p, l)):
  match p:
    case 0n:
      K.le.refl(l)
    case 1n++m:
      K.le.succ(l, Nat.add(m, l), add_le(m, l))

def part(p: Nat, +l: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, +ks: Names(), +el: {Price(ks, Sl.Instance.open(i), t) == Nat.add(p, 1n+l) : Nat}, w: Pays<Go.Wo(t, i, names, over, q, False{}), t, i, ks>, -fits: Bool, -st: V.Stay) ->
  Less<Go.All(p, t, i, names, over, q, False{}, fits, st), t, ks, Sl.Instance.open(i), 1n+l>:
  match p w:
    case 0n _:
      Less{Runs.of(t), runs_self(t), (%runs_self(t) : {Price(ks, Sl.Instance.open(i), _) == 1n+l : Nat}; el)}
    case 1n++m Pays{+j, +left, +rest, +e, +ep, +s, +hm, _}:
      +open = Sl.Instance.open(i)
      +en = {Equal.trans(Nat, left, Price(ks, open, t), 1n+Nat.add(m, 1n+l), ep, el) : {left == 1n+Nat.add(m, 1n+l) : Nat}}
      %Equal.sym(V.Work, Go.Wo(t, i, names, over, q, False{}), V.Work.run{Go.Runs(t, rest), V.Run{j, left}}, e) : Less<Go.Worked.t(Go.Go(1n+m, _, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t)))), t, ks, open, 1n+l>
      %Equal.sym(Nat, left, 1n+Nat.add(m, 1n+l), en) : Less<Go.Worked.t(Go.Go(1n+m, V.Work.run{Go.Runs(t, rest), V.Run{j, _}}, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t)))), t, ks, open, 1n+l>
      %Equal.sym(V.Worked, Go.Go(1n+m, V.Work.run{Go.Runs(t, rest), V.Run{j, 1n+Nat.add(m, 1n+l)}}, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t))), V.Worked{0n, V.Tried.wait(Go.Runs(t, rest), V.Run{j, 1n+l})}, go_wait(1n+m, l, j, Go.Runs(t, rest), i, names, over, q, V.Stay.or(fits, st, V.Tried.x(t)))) :
        Less<Go.Worked.t(_), t, ks, open, 1n+l>
      Less{Con{V.Run{j, 1n+l}, rest}, price_runs(t, ks, open, j, 1n+l, rest), price_wait(t, ks, open, j, left, 1n+l, rest, s, (%Equal.sym(Nat, left, 1n+Nat.add(m, 1n+l), en) : Go.Le(1n+l, _); add_le(1n+m, 1n+l)), hm)}
