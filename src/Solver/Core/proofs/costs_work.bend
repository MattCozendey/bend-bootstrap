import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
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

def left_is(rs: Runs(), +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), +new: V.Run) -> {V.Run.left(V.Taken.r(V.Runs.take(rs, step, ks, c, open, new))) == V.Runs.least(rs, step, ks, c, open, V.Run.left(new)) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +x = V.Runs.take(rest, step, ks, c, open, new)
      +l = V.Runs.least(rest, step, ks, c, open, V.Run.left(new))
      %left_is(rest, step, ks, c, open, new) : {V.Run.left(V.Taken.r(V.Taken.if(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(x))), r, rest, x))) == V.Nat.if(V.Run.is_less(r, step, ks, c, open, _), V.Run.left(r), _) : Nat}
      {\{True: \{V.Taken: _ => _ => {==}; \{}}; \{False: \{V.Taken: _ => _ => {==}; \{}}; \{}}} : @b2: Bool -> @+x2: V.Taken -> {V.Run.left(V.Taken.r(V.Taken.if(b2, r, rest, x2))) == V.Nat.if(b2, V.Run.left(r), V.Run.left(V.Taken.r(x2))) : Nat}}(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(x))), x)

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

def leasts(rs: Runs(), +i: S.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +ks: Names()) ->
  {V.Run.left(V.Taken.r(V.Runs.take(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks)))) == V.Runs.least(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), Own(x, ps, os, ks)) : Nat}:
  +rs = rs
  %{(+c = V.Names.part(ks, x); Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(0, V.Part.units(c, V.Part.known(0n, ps, os, c))), V.Part.units(c, V.Part.known(0n, ps, os, c)), Le.add_none(V.Part.units(c, V.Part.known(0n, ps, os, c))))) : {V.Run.left(New(i, x, ps, os, ks)) == Own(x, ps, os, ks) : Nat}} : {V.Run.left(V.Taken.r(V.Runs.take(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks)))) == V.Runs.least(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), _) : Nat}
  left_is(rs, 0n, ks, V.Names.part(ks, x), Sl.Instance.open(i), New(i, x, ps, os, ks))

# the work of a page that asks for no more than each question needs
def pays(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), b: Blank(ks, Sl.Instance.open(i), t), hm: Marked(ks, Sl.Instance.open(i), over, t), hs: Go.Rests(t)) -> Pays<Go.Wo(t, i, names, over, q, False{}), t, i, ks>:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +open = Sl.Instance.open(i)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), [V.Want{ks, 0n}],
          Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), Go.Wanted(False{}, x, ps, os, fs, ks, open, over), [V.Want{ks, 0n}], Go.wanted_is(False{}, i, names, over, q, False{}, x, ps, os, fs, ks, ea), Wa.wanted(x, ps, os, fs, ks, open, over, hm, b))) :
        Pays<V.Work.then(Bool.or(V.Wants.any(_), True{}), _, u => V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g), Go.Tr(w, x, ps, os, fs, rs, g), i, ks>
      {\{S.Instance: +book => +open3 => (+ii = {S.Instance{book, open3} : S.Instance}; +ws = {[V.Want{ks, 0n}] : List<&2, V.Want>}; +c = V.Names.part(ks, x); +new = New(ii, x, ps, os, ks); %Equal.sym(Names(), List.append(&2, List<&2, Word(8n)>, ks, Nil{}), ks, Go.app_nil(ks)) : Pays<V.Work.taken(V.Runs.best(rs, 0n, V.Job.pick(V.Job.of(_, 0n, ii, x, ps, os), u2 => V.Wants.plain(ws, over), ks, 0n, ii, x, ps, os), open3), w, x, ps, os, fs, g), Go.Tr(w, x, ps, os, fs, rs, g), ii, ks>; %Equal.sym(V.Job, V.Job.pick(V.Job.of(ks, 0n, ii, x, ps, os), u2 => V.Wants.plain(ws, over), ks, 0n, ii, x, ps, os), V.Job.of(ks, 0n, ii, x, ps, os), Go.pick_same(V.Job.of(ks, 0n, ii, x, ps, os), u2 => V.Wants.plain(ws, over), ks, 0n, ii, x, ps, os, {==}, Go.plain_if(Y.Names.meet(ks, over), ks))) : Pays<V.Work.taken(V.Runs.best(rs, 0n, _, open3), w, x, ps, os, fs, g), Go.Tr(w, x, ps, os, fs, rs, g), ii, ks>; {\{Br.Least: \{V.Run: +j => +left => +rest => +e => +s => +m => (+open2 = Sl.Instance.open(ii); +c2 = V.Names.part(ks, x); +new2 = New(ii, x, ps, os, ks); +own = Own(x, ps, os, ks); +take = V.Runs.take(rs, 0n, ks, c2, open2, new2); +el = Equal.trans(Nat, left, V.Run.left(V.Taken.r(take)), V.Runs.least(rs, 0n, ks, c2, open2, own), Equal.cong(V.Taken, Nat, y => V.Run.left(V.Taken.r(y)), V.Taken{V.Run{j, left}, rest}, take, Equal.trans(V.Taken, V.Taken{V.Run{j, left}, rest}, V.Runs.take(rs, 0n, ks, c, open3, new), take, Equal.sym(V.Taken, V.Runs.take(rs, 0n, ks, c, open3, new), V.Taken{V.Run{j, left}, rest}, e), {==})), leasts(rs, ii, x, ps, os, ks)); Pays{j, left, rest, Equal.cong(V.Taken, V.Work, y => V.Work.taken(y, w, x, ps, os, fs, g), V.Runs.take(rs, 0n, ks, c, open3, new), V.Taken{V.Run{j, left}, rest}, e), el, s, (%leasts(rest, ii, x, ps, os, ks) : Go.Le(left, _); m), (%e : Go.Good(x, ks, c2, open2, 0n, _); Go.take_good(rs, x, ks, c, open3, 0n, new, hs, Go.new_fit(ks, 0n, ii, x, ps, os, open3)))}); \{}}; \{}} : @l2: Br.Least<V.Runs.take(rs, 0n, ks, c, open3, new), 0n, ks, V.Names.part(ks, x), Sl.Instance.open(ii), New(ii, x, ps, os, ks)> -> Pays<V.Work.taken(V.Runs.take(rs, 0n, ks, c, open3, new), w, x, ps, os, fs, g), Go.Tr(w, x, ps, os, fs, rs, g), ii, ks>}(Br.least(rs, 0n, ks, c, open3, new, Go.run_same(V.Job.of(ks, 0n, ii, x, ps, os), V.Job.units(V.Job.of(ks, 0n, ii, x, ps, os)), ks, 0n, c, open3, Go.same_refl(ks), {==})))); \{}} : @i2: S.Instance -> Pays<V.Work.want([V.Want{ks, 0n}], i2, over, w, x, ps, os, fs, rs, g), Go.Tr(w, x, ps, os, fs, rs, g), i2, ks>}(i)

# So much is paid
# ---------------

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

def part(p: Nat, +l: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: S.Question, +ks: Names(), +el: {Price(ks, Sl.Instance.open(i), t) == Nat.add(p, 1n+l) : Nat}, w: Pays<Go.Wo(t, i, names, over, q, False{}), t, i, ks>, -fits: Unit -> Bool, -st: V.Stay) ->
  Less<Go.All(p, t, i, names, over, q, False{}, fits, st), t, ks, Sl.Instance.open(i), 1n+l>:
  match p w:
    case 0n _:
      Less{Runs.of(t), runs_self(t), (%runs_self(t) : {Price(ks, Sl.Instance.open(i), _) == 1n+l : Nat}; el)}
    case 1n++m Pays{+j, +left, +rest, +e, +ep, +s, +hm, _}:
      +open = Sl.Instance.open(i)
      +en = {Equal.trans(Nat, left, Price(ks, open, t), 1n+Nat.add(m, 1n+l), ep, el) : {left == 1n+Nat.add(m, 1n+l) : Nat}}
      %Equal.sym(V.Work, Go.Wo(t, i, names, over, q, False{}), V.Work.run{Go.Runs(t, rest), V.Run{j, left}}, e) : Less<Go.Worked.t(Go.Go(1n+m, _, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names)))), t, ks, open, 1n+l>
      %Equal.sym(Nat, left, 1n+Nat.add(m, 1n+l), en) : Less<Go.Worked.t(Go.Go(1n+m, V.Work.run{Go.Runs(t, rest), V.Run{j, _}}, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names)))), t, ks, open, 1n+l>
      %Equal.sym(V.Worked, Go.Go(1n+m, V.Work.run{Go.Runs(t, rest), V.Run{j, 1n+Nat.add(m, 1n+l)}}, i, names, over, q, False{}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names))), V.Worked{0n, V.Tried.wait(Go.Runs(t, rest), V.Run{j, 1n+l})}, go_wait(1n+m, l, j, Go.Runs(t, rest), i, names, over, q, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names)))) :
        Less<Go.Worked.t(_), t, ks, open, 1n+l>
      Less{Con{V.Run{j, 1n+l}, rest}, {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @t2: V.Tried -> {V.Tried.wait(Go.Runs(t2, rest), V.Run{j, 1n+l}) == Go.Runs(t2, Con{V.Run{j, 1n+l}, rest}) : V.Tried}}(t), {\{V.Tried: _ => +x => +ps => +os => _ => _ => _ => hs3 => hm2 => (+c = V.Names.part(ks, x); +p2 = V.Runs.least(rest, 0n, ks, c, open, Own(x, ps, os, ks)); {\{True: \{True: hs2 => hl2 => {==}; \{False: hs2 => hl2 => K.ff({p2 == (1n+l) : Nat}, hl2); \{}}}; \{False: _ => hs2 => hl2 => K.ff({p2 == (1n+l) : Nat}, hs2); \{}}} : @sv2: Bool -> @le2: Bool -> @hs2: {sv2 == True{} : Bool} -> @hl2: {le2 == True{} : Bool} -> {V.Nat.if(Bool.and(sv2, le2), 1n+l, p2) == (1n+l) : Nat}}(V.Run.serves(V.Run{j, 1n+l}, 0n, ks, c, open), Nat.is_le(1n+l, p2), {\{V.Job: _ => _ => _ => _ => _ => _ => h2 => h2; \{}} : @j2: V.Job -> @h2: Br.Serves(V.Run{j2, left}, 0n, ks, c, open) -> Br.Serves(V.Run{j2, 1n+l}, 0n, ks, c, open)}(j, hs3), K.le.trans(1n+l, left, p2, (%Equal.sym(Nat, left, 1n+Nat.add(m, 1n+l), en) : Go.Le(1n+l, _); add_le(1n+m, 1n+l)), hm2))); \{}} : @t3: V.Tried -> @hs3: Serves(ks, open, V.Tried.x(t3), V.Run{j, left}) -> @hm2: Go.Le(left, Price(ks, open, Go.Runs(t3, rest))) -> {Price(ks, open, Go.Runs(t3, Con{V.Run{j, 1n+l}, rest})) == (1n+l) : Nat}}(t, s, hm)}
