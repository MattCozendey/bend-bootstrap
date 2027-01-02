import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../spec.bend as D
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_price.bend as Pc
import ./checks_kept.bend as Kk
import ./solver_every.bend as E
import ./store_grow.bend as Gr
import ./ones_known.bend as Ok
import ../../../Shared/proofs/split.bend as By

# Each whole run takes a question further
# =======================================
#
# The work for one question for the names ks: a run that is paid whole shows them all, or it leaves a failure with a
# larger step than each one before it. There are three steps, so the work ends.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Fs() -> Data:
  List<&2, V.Failed>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def app_nil(ks: Names()) -> {List.append(&2, List<&2, Word(8n)>, ks, Nil{}) == ks : Names()}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      Equal.cong(Names(), Names(), x => Con{k, x}, List.append(&2, List<&2, Word(8n)>, rest, Nil{}), rest, app_nil(rest))

def max_l(a: Nat, b: Nat) -> Le(a, Nat.max(a, b)):
  match a b:
    case 0n b:
      K.le.of_zero(Nat.max(0n, b))
    case 1n++a 0n:
      K.le.refl(1n+a)
    case 1n+a 1n+b:
      max_l(a, b)

def max_r(a: Nat, b: Nat) -> Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b:
      K.le.refl(b)
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      max_r(a, b)

def max_least(a: Nat, b: Nat, m: Nat, ha: Le(a, m), hb: Le(b, m)) -> Le(Nat.max(a, b), m):
  match a b m:
    case 0n b m:
      hb
    case 1n+a 0n m:
      ha
    case 1n+a 1n+b 0n:
      ha
    case 1n+a 1n+b 1n+m:
      max_least(a, b, m, ha, hb)

# The step of the failures
# ------------------------

# what one failure adds to the step
def One(f: V.Failed, +ks: Names(), +c: V.Part, +open: Names()) -> Nat:
  +f = f
  V.Nat.if(V.Job.serves(V.Failed.j(f), ks, c, open), 1n+V.Failed.step(f), 0n)

def add_keep(fs: Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names()) -> Le(V.Fails.step(fs, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open)):
  match fs:
    case Nil{}:
      K.le.of_zero(V.Fails.step([f], ks, c, open))
    case Con{+x, +rest}:
      +a = One(x, ks, c, open)
      +r = V.Fails.step(rest, ks, c, open)
      +r2 = V.Fails.step(V.Fails.add(rest, f), ks, c, open)
      max_least(a, r, Nat.max(a, r2), max_l(a, r2), K.le.trans(r, r2, Nat.max(a, r2), add_keep(rest, f, ks, c, open), max_r(a, r2)))

def add_new(fs: Fs(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names()) -> Le(One(f, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open)):
  match fs:
    case Nil{}:
      max_l(One(f, ks, c, open), 0n)
    case Con{+x, +rest}:
      +r2 = V.Fails.step(V.Fails.add(rest, f), ks, c, open)
      K.le.trans(One(f, ks, c, open), r2, Nat.max(One(x, ks, c, open), r2), add_new(rest, f, ks, c, open), max_r(One(x, ks, c, open), r2))

# a run that can not serve the names is not near
def far_job(same: Bool, inside: Bool, fit: Bool, any: Bool, -r: Nat, -b: Bool, h: {Bool.or(Bool.or(same, inside), b) == False{} : Bool}) ->
  Sp.And<{Bool.or(same, Bool.and(fit, Bool.and(inside, any))) == False{} : Bool}, {b == False{} : Bool}>:
  match same inside fit:
    case True{} _ _:
      K.ft(Sp.And<{same == False{} : Bool}, {b == False{} : Bool}>, h)
    case False{} True{} _:
      K.ft(Sp.And<{Bool.and(fit, any) == same : Bool}, {b == same : Bool}>, h)
    case False{} False{} True{}:
      Sp.And{{==}, h}
    case False{} False{} False{}:
      Sp.And{{==}, h}

def near_no(fs: Fs(), +ks: Names(), +c: V.Part, +open: Names(), +h: {V.Fails.near(fs, ks) == False{} : Bool}) -> {V.Fails.step(fs, ks, c, open) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{V.Failed{V.Job{+asked, +p, _, +step, +choices, +fit}, _, _}, +rest}:
      +any = Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(c, open))
      +serves = Bool.or(V.Names.same(asked, ks), Bool.and(fit, Bool.and(Y.Names.in(ks, V.Part.s(p)), any)))
      +far = far_job(V.Names.same(asked, ks), Y.Names.in(ks, V.Part.s(p)), fit, any, 0n, V.Fails.near(rest, ks), h)
      %Equal.sym(Bool, serves, False{}, E.And.l({serves == False{} : Bool}, {V.Fails.near(rest, ks) == False{} : Bool}, far)) : {Nat.max(V.Nat.if(_, 1n+step, 0n), V.Fails.step(rest, ks, c, open)) == 0n : Nat}
      near_no(rest, ks, c, open, E.And.r({serves == False{} : Bool}, {V.Fails.near(rest, ks) == False{} : Bool}, far))

# What is wanted for the names
# ----------------------------

def Wanted(more: Bool, x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, fs: Fs(), +ks: Names(), open: Names(), over: Nm.Trie<Bool>) -> List<&2, V.Want>:
  V.Want.look(V.Known.all(ks, ps, os), more, x, fs, ks, open, over, Nil{})

type Look<-ws: List<&2, V.Want>, -ks: Names(), -s: Nat> is Data:
  Look.none{e: {ws == Nil{} : List<&2, V.Want>}}
  Look.one{step: Nat, e: {ws == [V.Want{ks, step}] : List<&2, V.Want>}, le: Le(s, step)}

def look(+more: Bool, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>) -> Look<Wanted(more, x, ps, os, fs, ks, open, over), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>:
  {\{True: _ => ee2 => Look.none{{==}}; \{False: \{True: ee2 => (%Equal.sym(Bool, V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), True{}, ee2) : Look<V.Want.read(_, V.Fails.near(fs, ks), more, x, fs, ks, open, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>; Look.none{{==}}); \{False: ee2 => (%Equal.sym(Bool, V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), False{}, ee2) : Look<V.Want.read(_, V.Fails.near(fs, ks), more, x, fs, ks, open, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>; By.bool.of(V.Fails.near(fs, ks), near => Look<V.Want.read(False{}, near, more, x, fs, ks, open, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>, en => (+c = V.Names.part(ks, x); By.bool(Bool.or(V.Fails.clear(fs, ks, c), V.Fails.are_done(more, fs, ks, c, open)), done => Look<V.Want.if(done, ks, V.Fails.step(fs, ks, c, open), Nil{}), ks, V.Fails.step(fs, ks, c, open)>, Look.none{{==}}, Look.one{V.Fails.step(fs, ks, c, open), {==}, K.le.refl(V.Fails.step(fs, ks, c, open))})), en => Look.one{0n, {==}, (%Equal.sym(Nat, V.Fails.step(fs, ks, V.Names.part(ks, x), open), 0n, near_no(fs, ks, V.Names.part(ks, x), open, en)) : Le(_, 0n); {==})})); \{}}}; \{}}} : @proven2: Bool -> @enough2: Bool -> @ee2: {V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)) == enough2 : Bool} -> Look<V.Want.look(proven2, more, x, fs, ks, open, over, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>}(V.Known.all(ks, ps, os), V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), {==})

# The run that is taken
# ---------------------

def Job.asked(j: V.Job) -> Names():
  match j:
    case V.Job{asked, _, _, _, _, _}:
      asked

def Job.step(j: V.Job) -> Nat:
  match j:
    case V.Job{_, _, _, step, _, _}:
      step

def Job.part(j: V.Job) -> V.Part:
  match j:
    case V.Job{_, p, _, _, _, _}:
      p

# what the runs that wait have
def Waits(-x: Sh.Shelf, r: V.Run) -> Data:
  match r:
    case V.Run{+j, left}:
      Sp.And<{Job.part(j) == V.Names.part(Job.asked(j), x) : V.Part}, {N.fits(32n, left) == True{} : Bool}>

def Fit(-x: Sh.Shelf, +ks: Names(), +c: V.Part, +open: Names(), +step: Nat, +r: V.Run) -> Data:
  Sp.And<Sp.And<Waits(x, r), Le(V.Run.left(r), Pc.Units(c))>, {V.Run.serves(r, step, ks, c, open) == True{} : Bool}>

def Good(-x: Sh.Shelf, +ks: Names(), +c: V.Part, +open: Names(), +step: Nat, t: V.Taken) -> Data:
  match t:
    case V.Taken{r, _}:
      Fit(x, ks, c, open, step, r)

def take_good(rs: List<&2, V.Run>, -x: Sh.Shelf, +ks: Names(), +c: V.Part, +open: Names(), +step: Nat, +new: V.Run, hs: Sp.Every(V.Run, rs, r => Waits(x, r)), hn: Fit(x, ks, c, open, step, new)) -> Good(x, ks, c, open, step, V.Runs.take(rs, step, ks, c, open, new)):
  match rs hs:
    case Nil{} _:
      hn
    case Con{+r, +rest} Sp.And{hr, hrest}:
      +t = V.Runs.take(rest, step, ks, c, open, new)
      +g = {take_good(rest, x, ks, c, open, step, new, hrest, hn) : Good(x, ks, c, open, step, t)}
      {\{True: \{V.Taken: _ => _ => h2 => g2 => h2({==}); \{}}; \{False: \{V.Taken: _ => _ => h2 => g2 => g2; \{}}; \{}}} : @b2: Bool -> @t2: V.Taken -> @h2: ({b2 == True{} : Bool} -> Fit(x, ks, c, open, step, r)) -> @g2: Good(x, ks, c, open, step, t2) -> Good(x, ks, c, open, step, V.Taken.if(b2, r, rest, t2))}(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(t))), t, +e => (Sp.And{Sp.And{hr, K.le.trans(V.Run.left(r), V.Run.left(V.Taken.r(t)), Pc.Units(c), K.and.r(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(t))), e), {\{V.Taken: _ => _ => \{Sp.And: \{Sp.And: _ => l => _ => l; \{}}; \{}}; \{}} : @t3: V.Taken -> @g3: Good(x, ks, c, open, step, t3) -> Le(V.Run.left(V.Taken.r(t3)), Pc.Units(c))}(t, g))}, K.and.l(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(t))), e)}), g)

# For one question it is the run for its names, or one that waits and serves them
# -------------------------------------------------------------------------------

def fit_same(j: V.Job, +ks: Names(), +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, e: {j == V.Job.of(ks, step, i, x, ps, os) : V.Job}) -> {V.Job.fit(j, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}:
  match j:
    case V.Job{_, _, _, _, _, True{}}:
      e
    case V.Job{_, _, _, _, _, False{}}:
      {==}

type Plain<-plain: Names(), -ks: Names()> is Data:
  Plain.none{e: {plain == Nil{} : Names()}}
  Plain.same{e: {plain == ks : Names()}}

def plain_same(plain: Names(), j: V.Job, +ks: Names(), +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, e: {j == V.Job.of(ks, step, i, x, ps, os) : V.Job}, h: Plain<plain, ks>) ->
  {V.Job.plain(plain, j, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}:
  match plain h:
    case Nil{} _:
      fit_same(j, ks, step, i, x, ps, os, e)
    case Con{+k, +rest} Plain.none{ek}:
      K.ff({V.Job.plain(plain, j, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}, Equal.cong(Names(), Bool, y => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @ks2: Names() -> Bool}(y), plain, Nil{}, ek))
    case Con{+k, +rest} Plain.same{ek}:
      fit_same(V.Job.of(plain, step, i, x, ps, os), ks, step, i, x, ps, os, Equal.cong(Names(), V.Job, y => V.Job.of(y, step, i, x, ps, os), plain, ks, ek))

def pick_same(j: V.Job, plain: Unit -> Names(), +ks: Names(), +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, e: {j == V.Job.of(ks, step, i, x, ps, os) : V.Job}, h: Plain<plain(Unit{}), ks>) ->
  {V.Job.pick(j, plain, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}:
  match j:
    case V.Job{_, _, _, _, Nil{}, True{}}:
      e
    case V.Job{+asked, +p, +old, +b, Con{+y, +ys}, +f}:
      plain_same(plain(Unit{}), j, ks, step, i, x, ps, os, e, h)
    case V.Job{+asked, +p, +old, +b, Nil{}, False{}}:
      plain_same(plain(Unit{}), j, ks, step, i, x, ps, os, e, h)

def plain_if(holed: Bool, +ks: Names()) -> Plain<V.Wants.plain.if(holed, ks, Nil{}), ks>:
  match holed:
    case True{}:
      Plain.none{{==}}
    case False{}:
      Plain.same{app_nil(ks)}

# One step of the work
# --------------------

def Tr(w: List<&2, Bk.Term>, x: Sh.Shelf, ps: List<&2, V.Part>, os: Nm.Trie<On.One>, fs: Fs(), rs: List<&2, V.Run>, g: Nm.Trie<V.Glance>) -> V.Tried:
  V.Tried{w, x, ps, os, fs, rs, g}

def same_refl(ks: Names()) -> {V.Names.same(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.and(_, V.Names.same(rest, rest)) == True{} : Bool}
      same_refl(rest)

def run_same(j: V.Job, -left: Nat, +ks: Names(), +step: Nat, +c: V.Part, +open: Names(), +hs: {V.Names.same(Job.asked(j), ks) == True{} : Bool}, hl: Le(step, Job.step(j))) -> {V.Run.serves(V.Run{j, left}, step, ks, c, open) == True{} : Bool}:
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +rest = Bool.and(fit, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(c, open))))
      +stays = Bool.not(V.Job.stays(j))
      K.and.i(Nat.is_le(step, b), Bool.and(Bool.or(V.Names.same(asked, ks), rest), Bool.or(stays, V.Names.same(asked, ks))), hl,
        K.and.i(Bool.or(V.Names.same(asked, ks), rest), Bool.or(stays, V.Names.same(asked, ks)),
          (%Equal.sym(Bool, V.Names.same(asked, ks), True{}, hs) : {Bool.or(_, rest) == True{} : Bool}; {==}),
          (%Equal.sym(Bool, V.Names.same(asked, ks), True{}, hs) : {Bool.or(stays, _) == True{} : Bool}; By.bool(stays, b2 => {Bool.or(b2, True{}) == True{} : Bool}, {==}, {==}))))

# the new run serves
def new_fit(+ks: Names(), +step: Nat, i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +open: Names()) -> Fit(x, ks, V.Names.part(ks, x), open, step, V.Run.of(V.Job.of(ks, step, i, x, ps, os))):
  match i:
    case D.Instance{+book, +holes}:
      +c = V.Names.part(ks, x)
      +j = V.Job.of(ks, step, i, x, ps, os)
      Sp.And{Sp.And{Sp.And{{==}, Gr.nat_ok(U32.add(V.Step.units(step), V.Part.units(c, V.Part.known(step, ps, os, c))))}, Pc.run_less(step, c, V.Part.known(step, ps, os, c))}, run_same(j, V.Job.units(j), ks, step, c, open, same_refl(ks), K.le.refl(step))}

def Runs(t: V.Tried, runs: List<&2, V.Run>) -> V.Tried:
  match t:
    case V.Tried{w, x, ps, os, fs, _, g}:
      V.Tried{w, x, ps, os, fs, runs, g}

# What the work is for one question for the names ks. out: what is so when nothing is wanted
type Began<-w: V.Work, -t: V.Tried, -ks: Names(), -open: Names(), -s: Nat, -out: Data> is Data:
  Began.idle{e: {w == V.Work.idle{t} : V.Work}, done: out}
  Began.run{
    step: Nat, runs: List<&2, V.Run>, r: V.Run, e: {w == V.Work.run{Runs(t, runs), r} : V.Work}, le: Le(s, step),
    fit: Fit(V.Tried.x(t), ks, V.Names.part(ks, V.Tried.x(t)), open, step, r)}

# one want, and the run for it
def want_one(+s: Nat, +step: Nat, +i: D.Instance, +over: Nm.Trie<Bool>, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ks: Names(), -out: Data,
  le: Le(s, step), hs: Sp.Every(V.Run, rs, r => Waits(x, r))) -> Began<V.Work.want([V.Want{ks, step}], i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, out>:
  +ws = {[V.Want{ks, step}] : List<&2, V.Want>}
  +st = Nat.max(step, 0n)
  %Equal.sym(Names(), List.append(&2, List<&2, Word(8n)>, ks, Nil{}), ks, app_nil(ks)) :
    Began<V.Work.taken(V.Runs.best(rs, st, V.Job.pick(V.Job.of(_, st, i, x, ps, os), u => V.Wants.plain(ws, over), ks, st, i, x, ps, os), Sl.Instance.open(i)), w, x, ps, os, fs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, out>
  %Equal.sym(V.Job, V.Job.pick(V.Job.of(ks, st, i, x, ps, os), u => V.Wants.plain(ws, over), ks, st, i, x, ps, os), V.Job.of(ks, st, i, x, ps, os),
      pick_same(V.Job.of(ks, st, i, x, ps, os), u => V.Wants.plain(ws, over), ks, st, i, x, ps, os, {==}, plain_if(Y.Names.meet(ks, over), ks))) :
    Began<V.Work.taken(V.Runs.best(rs, st, _, Sl.Instance.open(i)), w, x, ps, os, fs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, out>
  {\{V.Taken: +r2 => +runs => h2 => Began.run{st, runs, r2, {==}, K.le.trans(s, step, st, le, max_l(step, 0n)), h2}; \{}} : @k2: V.Taken -> @h2: Good(x, ks, V.Names.part(ks, x), Sl.Instance.open(i), st, k2) -> Began<V.Work.taken(k2, w, x, ps, os, fs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, out>}(V.Runs.best(rs, st, V.Job.of(ks, st, i, x, ps, os), Sl.Instance.open(i)), {\{D.Instance: +book => +open => take_good(rs, x, ks, V.Names.part(ks, x), open, st, V.Run.of(V.Job.of(ks, st, D.Instance{book, open}, x, ps, os)), hs, new_fit(ks, st, D.Instance{book, open}, x, ps, os, open)); \{}} : @i2: D.Instance -> Good(x, ks, V.Names.part(ks, x), Sl.Instance.open(i2), st, V.Runs.best(rs, st, V.Job.of(ks, st, i2, x, ps, os), Sl.Instance.open(i2)))}(i))

# The work for one question
# -------------------------

def Asks(q: D.Question, names: Nm.Trie<Bool>, ks: Names()) -> Data:
  {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}

# no run is wanted, also when a larger one is asked for
def Settled(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, t: V.Tried) -> Data:
  match t:
    case V.Tried{_, +x, +ps, +os, +fs, _, _}:
      Sp.And<{Wanted(False{}, x, ps, os, fs, ks, open, over) == Nil{} : List<&2, V.Want>}, {Wanted(True{}, x, ps, os, fs, ks, open, over) == Nil{} : List<&2, V.Want>}>

def Wo(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool) -> V.Work:
  V.Work.of(t, i, names, over, [q], ag)

def wanted_is(+more: Bool, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), ea: Asks(q, names, ks)) ->
  {V.Wants.of([q], names, more, x, ps, os, fs, Sl.Instance.open(i), over) == Wanted(more, x, ps, os, fs, ks, Sl.Instance.open(i), over) : List<&2, V.Want>}:
  %Equal.sym(V.Ask, V.Question.ask(q, names), V.Ask.goals{ks}, ea) : {V.Want.ask(_, more, x, ps, os, fs, Sl.Instance.open(i), over, Nil{}) == Wanted(more, x, ps, os, fs, ks, Sl.Instance.open(i), over) : List<&2, V.Want>}
  {==}

# the step of the failures that the question has
def Step(+ks: Names(), +open: Names(), t: V.Tried) -> Nat:
  match t:
    case V.Tried{_, x, _, _, fs, _, _}:
      V.Fails.step(fs, ks, V.Names.part(ks, x), open)

def Rests(t: V.Tried) -> Data:
  match t:
    case V.Tried{_, +x, _, _, _, rs, _}:
      Sp.Every(V.Run, rs, r => Waits(x, r))

def begins(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Asks(q, names, ks), hs: Rests(t)) ->
  Began<Wo(t, i, names, over, q, True{}), t, ks, Sl.Instance.open(i), Step(ks, Sl.Instance.open(i), t), Settled(ks, Sl.Instance.open(i), over, t)>:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +open = Sl.Instance.open(i)
      +a = Wanted(False{}, x, ps, os, fs, ks, open, over)
      +b = Wanted(True{}, x, ps, os, fs, ks, open, over)
      +s = V.Fails.step(fs, ks, V.Names.part(ks, x), open)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), a, wanted_is(False{}, i, names, over, q, True{}, x, ps, os, fs, ks, ea)) :
        Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u => V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, open, s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), b, wanted_is(True{}, i, names, over, q, True{}, x, ps, os, fs, ks, ea)) :
        Began<V.Work.then(Bool.or(V.Wants.any(a), False{}), a, u => _, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, open, s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>
      {\{Look.one: +step => +e => +le => _ => (%Equal.sym(List<&2, V.Want>, a, [V.Want{ks, step}], e) : Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u2 => b, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>; want_one(s, step, i, over, w, x, ps, os, fs, rs, g, ks, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>, le, hs)); \{Look.none: +e => \{Look.one: +step => +f => +le => (%Equal.sym(List<&2, V.Want>, a, Nil{}, e) : Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u2 => b, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>; %Equal.sym(List<&2, V.Want>, b, [V.Want{ks, step}], f) : Began<V.Work.want(_, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>; want_one(s, step, i, over, w, x, ps, os, fs, rs, g, ks, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>, le, hs)); \{Look.none: +f => (%Equal.sym(List<&2, V.Want>, a, Nil{}, e) : Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u2 => b, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>; %Equal.sym(List<&2, V.Want>, b, Nil{}, f) : Began<V.Work.want(_, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>; Began.idle{{==}, Sp.And{Equal.trans(List<&2, V.Want>, a, a, Nil{}, {==}, e), Equal.trans(List<&2, V.Want>, b, b, Nil{}, {==}, f)}}); \{}}}; \{}}} : @a2: Look<a, ks, s> -> @b2: Look<b, ks, s> -> Began<V.Work.then(Bool.or(V.Wants.any(a), False{}), a, u3 => b, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{a == Nil{} : List<&2, V.Want>}, {b == Nil{} : List<&2, V.Want>}>>}(look(False{}, x, ps, os, fs, ks, open, over), look(True{}, x, ps, os, fs, ks, open, over))

def settled_idle(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), h: Settled(ks, Sl.Instance.open(i), over, t)) -> {Wo(t, i, names, over, q, ag) == V.Work.idle{t} : V.Work}:
  match t ag h:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} True{} Sp.And{ha, hb}:
      +open = Sl.Instance.open(i)
      +a = Wanted(False{}, x, ps, os, fs, ks, open, over)
      +b = Wanted(ag, x, ps, os, fs, ks, open, over)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), Nil{}, Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), a, Nil{}, wanted_is(False{}, i, names, over, q, ag, x, ps, os, fs, ks, ea), ha)) :
        {V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u => V.Wants.of([q], names, ag, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g) == V.Work.idle{Tr(w, x, ps, os, fs, rs, g)} : V.Work}
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, ag, x, ps, os, fs, open, over), Nil{}, Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, ag, x, ps, os, fs, open, over), b, Nil{}, wanted_is(ag, i, names, over, q, ag, x, ps, os, fs, ks, ea), hb)) :
        {V.Work.want(_, i, over, w, x, ps, os, fs, rs, g) == V.Work.idle{Tr(w, x, ps, os, fs, rs, g)} : V.Work}
      {==}
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} False{} Sp.And{ha, _}:
      +open = Sl.Instance.open(i)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, ag, x, ps, os, fs, open, over), Nil{}, Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, ag, x, ps, os, fs, open, over), Wanted(ag, x, ps, os, fs, ks, open, over), Nil{}, wanted_is(ag, i, names, over, q, ag, x, ps, os, fs, ks, ea), ha)) :
        {V.Work.then(Bool.or(V.Wants.any(_), True{}), _, u => V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g) == V.Work.idle{Tr(w, x, ps, os, fs, rs, g)} : V.Work}
      {==}

# The core hears of a run when it is paid
# ---------------------------------------

# st: the core that stays. It is linear: a lemma passes it on once, and splits it where the run asks it
def Go(n: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, st: V.Stay) -> V.Worked:
  Pair.fst(V.Worked, V.Stay, V.Work.go(n, w, i, names, over, [q], ag, st))

# What was heard stays
# --------------------

def Kept(+k: Nat, +ks: Names(), +open: Names(), t: V.Tried) -> Data:
  Le(k, Step(ks, open, t))

def heard_keep(h: V.Heard, +j: V.Job, t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h0: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.heard(h, j, t)):
  match h t:
    case V.Heard{Nil{}, True{}} V.Tried{_, _, _, _, _, _, _}:
      h0
    case V.Heard{Nil{}, False{}} V.Tried{_, +x, _, _, +fs, _, _}:
      +c = V.Names.part(ks, x)
      +f = {V.Failed{j, Nil{}, False{}} : V.Failed}
      K.le.trans(k, V.Fails.step(fs, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open), h0, add_keep(fs, f, ks, c, open))
    case V.Heard{Con{+y, +ys}, +sure} V.Tried{_, +x, _, _, +fs, _, _}:
      +c = V.Names.part(ks, x)
      +f = {V.Failed{j, Con{y, ys}, sure} : V.Failed}
      K.le.trans(k, V.Fails.step(fs, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open), h0, add_keep(fs, f, ks, c, open))

def run_keep(+j: V.Job, +t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), +h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.run(j, t)):
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +js = V.Names.out(V.Part.ks(p), V.Part.s(old))
      By.bool(V.Names.few(js, step, V.Part.ks(p)), few => Kept(k, ks, open, V.Tried.few(few, js, j, t)), (+t2 = V.Tried.small(js, t); +j2 = V.Job.again(j, t2); {\{V.Told: +y => xs => {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}} : @t22: V.Tried -> @h2: Kept(k, ks, open, t22) -> Kept(k, ks, open, V.Tried.shown(xs, t22))}(V.Tried.heard(y, j2, t2), heard_keep(y, j2, t2, k, ks, open, {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => h3 => h3; \{}} : @t3: V.Tried -> @h3: Kept(k, ks, open, t3) -> Kept(k, ks, open, V.Tried.small(js, t3))}(t, h))); \{}} : @x2: V.Told -> Kept(k, ks, open, V.Tried.told(x2, j2, t2))}(V.Job.told(j2, V.Tried.x(t2)))), heard_keep(V.Job.heard(j, V.Tried.x(t)), j, t, k, ks, open, h))

def Works(+k: Nat, +ks: Names(), +open: Names(), w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Kept(k, ks, open, t)
    case V.Work.run{t, _}:
      Kept(k, ks, open, t)

def want_keep(ws: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +k: Nat, +ks: Names(), +open: Names(),
  h: Le(k, V.Fails.step(fs, ks, V.Names.part(ks, x), open))) -> Works(k, ks, open, V.Work.want(ws, i, over, w, x, ps, os, fs, rs, g)):
  match ws:
    case Nil{}:
      h
    case Con{V.Want{+js, +step}, +rest}:
      +st = Nat.max(step, V.Wants.step(rest))
      +ws = {Con{V.Want{js, step}, rest} : List<&2, V.Want>}
      {\{V.Taken: _ => _ => h; \{}} : @k02: V.Taken -> Works(k, ks, open, V.Work.taken(k02, w, x, ps, os, fs, g))}(V.Runs.best(rs, st, V.Job.pick(V.Job.of(V.Wants.names(ws), st, i, x, ps, os), u => V.Wants.plain(ws, over), js, st, i, x, ps, os), Sl.Instance.open(i)))

def of_keep(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), +h: Kept(k, ks, open, t)) -> Works(k, ks, open, Wo(t, i, names, over, q, ag)):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +ws = V.Wants.of([q], names, False{}, x, ps, os, fs, Sl.Instance.open(i), over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(ag)), first => Works(k, ks, open, V.Work.then(first, ws, u => V.Wants.of([q], names, True{}, x, ps, os, fs, Sl.Instance.open(i), over), i, over, w, x, ps, os, fs, rs, g)), want_keep(ws, i, over, w, x, ps, os, fs, rs, g, k, ks, open, h), want_keep(V.Wants.of([q], names, True{}, x, ps, os, fs, Sl.Instance.open(i), over), i, over, w, x, ps, os, fs, rs, g, k, ks, open, h))

def Worked.t(w: V.Worked) -> V.Tried:
  match w:
    case V.Worked{_, t}:
      t

def kept_of_keep(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h0: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.kept.of(ds, bs, j, t)):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      {\{V.Heard: \{Nil: _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => h02 => h02; \{}}; \{Con: +y => +ys => _ => \{V.Tried: _ => +x2 => _ => _ => +fs2 => _ => _ => h02 => (+c = V.Names.part(ks, x2); +f = {V.Failed{j, Con{y, ys}, False{}} : V.Failed}; K.le.trans(k, V.Fails.step(fs2, ks, c, open), V.Fails.step(V.Fails.add(fs2, f), ks, c, open), h02, add_keep(fs2, f, ks, c, open))); \{}}; \{}}}; \{}} : @h2: V.Heard -> @t2: V.Tried -> @h02: Kept(k, ks, open, t2) -> Kept(k, ks, open, V.Tried.kept.heard(h2, j, t2))}(V.Heard.of(ds, bs, 0n, Nil{}, True{}), V.Tried{w, x, ps, V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j)), os), fs, rs, g}, h0)

def wait_keep(t: V.Tried, -r: V.Run, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.wait(t, r)):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      h

# A run that is accepted whole shows the names
# --------------------------------------------

def names_eq(a: Names(), b: Names(), h: {V.Names.same(a, b) == True{} : Bool}) -> {a == b : Names()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+j, +a} Con{+k, +b}:
      +h = h
      %Np.name.eq(j, k, K.and.l(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{_, b} : Names()}
      Equal.cong(Names(), Names(), x => Con{j, x}, a, b, names_eq(a, b, K.and.r(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)))
    case Nil{} Con{+k, +b}:
      K.ff({a == Con{k, b} : Names()}, h)
    case Con{+j, +a} Nil{}:
      K.ff({Con{j, a} == b : Names()}, h)

def in_all(ks: Names(), +p: V.Part, +rest: List<&2, V.Part>, +h: {Y.Names.in(ks, V.Part.s(p)) == True{} : Bool}) -> {V.Parts.all(ks, Con{p, rest}) == True{} : Bool}:
  match ks p:
    case Nil{} _:
      {==}
    case Con{+k, +more} V.Part{+js, +s}:
      K.and.i(Bool.or(Y.Marks.has(k, s), V.Parts.has(rest, k)), V.Parts.all(more, Con{p, rest}),
        (%Equal.sym(Bool, Y.Marks.has(k, s), True{}, K.and.l(Y.Marks.has(k, s), Y.Names.in(more, s), h)) : {Bool.or(_, V.Parts.has(rest, k)) == True{} : Bool}; {==}),
        in_all(more, p, rest, K.and.r(Y.Marks.has(k, s), Y.Names.in(more, s), h)))

def held_if(same: Bool, fit: Bool, +inside: Bool, -b: Bool, h: {Bool.or(same, Bool.and(fit, Bool.and(inside, b))) == True{} : Bool}, go: {same == True{} : Bool} -> {inside == True{} : Bool}) -> {inside == True{} : Bool}:
  match same fit:
    case True{} _:
      go({==})
    case False{} True{}:
      K.and.l(inside, b, h)
    case False{} False{}:
      K.ff({inside == True{} : Bool}, h)

# the part of a run that serves the names has them
def job_holds(j: V.Job, +x: Sh.Shelf, +ks: Names(), +c: V.Part, +open: Names(), ep: {Job.part(j) == V.Names.part(Job.asked(j), x) : V.Part}, h: {V.Job.serves(j, ks, c, open) == True{} : Bool},
  hk: {Y.Names.in(ks, V.Part.s(V.Names.part(ks, x))) == True{} : Bool}) -> {Y.Names.in(ks, V.Part.s(Job.part(j))) == True{} : Bool}:
  match j:
    case V.Job{+asked, +p, _, _, +choices, +fit}:
      held_if(V.Names.same(asked, ks), fit, Y.Names.in(ks, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(c, open)), h,
        e => (%Equal.sym(V.Part, p, V.Names.part(asked, x), ep) : {Y.Names.in(ks, V.Part.s(_)) == True{} : Bool};
              %Equal.sym(Names(), asked, ks, names_eq(asked, ks, e)) : {Y.Names.in(ks, V.Part.s(V.Names.part(_, x))) == True{} : Bool}; hk))

type After<-ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, -t: V.Tried> is Data:
  After.done{h: Settled(ks, open, over, t)}
  After.more{h: Kept(1n+s, ks, open, t)}

def settled_all(all: Bool, +x: Sh.Shelf, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, e: {all == True{} : Bool}) ->
  Sp.And<{V.Want.look(all, False{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(all, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>:
  match all:
    case True{}:
      Sp.And{{==}, {==}}
    case False{}:
      K.ff(Sp.And<{V.Want.look(all, all, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(all, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>, e)

def ends_more(+j: V.Job, +why: List<&2, V.Why>, +sure: Bool, +fs: Fs(), +s: Nat, +ks: Names(), +c: V.Part, +open: Names(), h: {V.Job.serves(j, ks, c, open) == True{} : Bool}, le: Le(s, Job.step(j))) -> Le(1n+s, V.Fails.step(V.Fails.add(fs, V.Failed{j, why, sure}), ks, c, open)):
  +f = {V.Failed{j, why, sure} : V.Failed}
  K.le.trans(1n+s, One(f, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open), {\{V.Job: +asked => +p => +old => +step => +choices => +fit => h2 => le2 => (%Equal.sym(Bool, V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open), True{}, h2) : Le(1n+s, V.Nat.if(_, 1n+step, 0n)); le2); \{}} : @j2: V.Job -> @h2: {V.Job.serves(j2, ks, c, open) == True{} : Bool} -> @le2: Le(s, Job.step(j2)) -> Le(1n+s, One(V.Failed{j2, why, sure}, ks, c, open))}(j, h, le), add_new(fs, f, ks, c, open))

def ends(h: V.Heard, +j: V.Job, t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hs: {V.Job.serves(j, ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, +le: Le(s, Job.step(j)), +ep: {Job.part(j) == V.Names.part(Job.asked(j), V.Tried.x(t)) : V.Part},
  +hk: {Y.Names.in(ks, V.Part.s(V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}) -> After<ks, open, over, s, V.Tried.heard(h, j, t)>:
  match h t:
    case V.Heard{Nil{}, True{}} V.Tried{_, +x, +ps, +os, +fs, _, _}:
      +p = V.Job.p(j)
      After.done{settled_all(V.Known.all(ks, V.Parts.add(p, ps), os), x, fs, ks, open, over, Ok.parts_known(ks, V.Parts.add(p, ps), os, in_all(ks, p, V.Parts.out(ps, p), (%{\{V.Job: _ => _ => _ => _ => _ => _ => {==}; \{}} : @j2: V.Job -> {Job.part(j2) == V.Job.p(j2) : V.Part}}(j) : {Y.Names.in(ks, V.Part.s(_)) == True{} : Bool}; job_holds(j, x, ks, V.Names.part(ks, x), open, ep, hs, hk)))))}
    case V.Heard{Nil{}, False{}} V.Tried{_, +x, _, _, +fs, _, _}:
      After.more{ends_more(j, Nil{}, False{}, fs, s, ks, V.Names.part(ks, x), open, hs, le)}
    case V.Heard{Con{+y, +ys}, +sure} V.Tried{_, +x, _, _, +fs, _, _}:
      After.more{ends_more(j, Con{y, ys}, sure, fs, s, ks, V.Names.part(ks, x), open, hs, le)}

def known_read_one(ks: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +k: List<&2, Word(8n)>, +shown: Names()) -> {V.Known.all(ks, ps, On.Ones.read(ones, k, shown)) == V.Known.all(ks, ps, ones) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, On.Ones.has(On.Ones.read(ones, k, shown), j), On.Ones.has(ones, j), By.bool.of(Sd.Name.is_eq(j, k), b => {On.Ones.has(On.Ones.read(ones, k, shown), j) == On.Ones.has(ones, j) : Bool}, +e => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {On.Ones.has(On.Ones.read(ones, k, shown), _) == On.Ones.has(ones, _) : Bool}; +o = Nm.Trie.get(On.One, k, ones); Equal.trans(Bool, On.Ones.has(On.Ones.read(ones, k, shown), k), On.One.stands(Some{On.One.read(o, shown)}), On.One.stands(o), Equal.cong(Maybe<&2, On.One>, Bool, m => On.One.stands(m), Nm.Trie.get(On.One, k, On.Ones.read(ones, k, shown)), Some{On.One.read(o, shown)}, Np.get.same(On.One, k, Some{On.One.read(o, shown)}, ones)), {\{Some: \{On.One: _ => _ => _ => {==}; \{On.One.kept: {==}; \{}}}; \{None: {==}; \{}}} : @o2: Maybe<&2, On.One> -> {On.One.stands(Some{On.One.read(o2, shown)}) == On.One.stands(o2) : Bool}}(o))), +e => Equal.cong(Maybe<&2, On.One>, Bool, m => On.One.stands(m), Nm.Trie.get(On.One, j, On.Ones.read(ones, k, shown)), Nm.Trie.get(On.One, j, ones), Np.get.other(On.One, j, k, Some{On.One.read(Nm.Trie.get(On.One, k, ones), shown)}, ones, e)))) : {Bool.and(Bool.or(V.Parts.has(ps, j), _), V.Known.all(rest, ps, On.Ones.read(ones, k, shown))) == V.Known.all(ks, ps, ones) : Bool}
      %Equal.sym(Bool, V.Known.all(rest, ps, On.Ones.read(ones, k, shown)), V.Known.all(rest, ps, ones), known_read_one(rest, ps, ones, k, shown)) : {Bool.and(Bool.or(V.Parts.has(ps, j), On.Ones.has(ones, j)), _) == V.Known.all(ks, ps, ones) : Bool}
      {==}

# what is known stays known after a read of the bodies that the checks read
def read_known(xs: List<&2, V.Shown>, +ks: Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, h: {V.Known.all(ks, ps, os) == True{} : Bool}) -> {V.Known.all(ks, ps, V.Ones.read(xs, os)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{V.Shown{True{}, +k, +js}, rest}:
      read_known(rest, ks, ps, On.Ones.read(os, k, js), (%Equal.sym(Bool, V.Known.all(ks, ps, On.Ones.read(os, k, js)), V.Known.all(ks, ps, os), known_read_one(ks, ps, os, k, js)) : {_ == True{} : Bool}; h))
    case Con{V.Shown{False{}, _, _}, rest}:
      read_known(rest, ks, ps, os, h)

# a settled question stays settled when it is known after the look as before
def settled_known(a: Bool, b: Bool, -x: Sh.Shelf, -fs: Fs(), -ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, ab: {a == True{} : Bool} -> {b == True{} : Bool},
  h: Sp.And<{V.Want.look(a, False{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(a, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>) ->
  Sp.And<{V.Want.look(b, False{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(b, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>:
  match a b:
    case True{} True{}:
      h
    case False{} False{}:
      h
    case _ True{}:
      Sp.And{{==}, {==}}
    case True{} False{}:
      K.ff(Sp.And<{V.Want.look(b, b, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(b, a, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>, ab({==}))

def shown_after(+xs: List<&2, V.Shown>, t: V.Tried, -s: Nat, +ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, h: After<ks, open, over, s, t>) -> After<ks, open, over, s, V.Tried.shown(xs, t)>:
  match t h:
    case V.Tried{_, +x, +ps, +os, +fs, _, _} After.done{y}:
      After.done{settled_known(V.Known.all(ks, ps, os), V.Known.all(ks, ps, V.Ones.read(xs, os)), x, fs, ks, open, over, e => read_known(xs, ks, ps, os, e), y)}
    case V.Tried{_, _, _, _, _, _, _} After.more{_}:
      h

# what the run of a job for the defs ks starts from
type Starts<-j: V.Job, -t: V.Tried, -s: Nat, -ks: Names(), -open: Names()> is Data:
  Starts{hs: {V.Job.serves(j, ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, le: Le(s, Job.step(j)), ep: {Job.part(j) == V.Names.part(Job.asked(j), V.Tried.x(t)) : V.Part},
    hk: {Y.Names.in(ks, V.Part.s(V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}, hst: {Bool.or(Bool.not(V.Job.stays(j)), V.Names.same(V.Job.asked(j), ks)) == True{} : Bool}}

def small_starts(-js: Names(), j: V.Job, t: V.Tried, -s: Nat, -ks: Names(), -open: Names(), h: Starts<j, t, s, ks, open>) -> Starts<V.Job.again(j, V.Tried.small(js, t)), V.Tried.small(js, t), s, ks, open>:
  match j t h:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _} Starts{_, _, _, _, _}:
      h

def job_ends(+j: V.Job, +t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>) -> After<ks, open, over, s, V.Tried.run(j, t)>:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +js = V.Names.out(V.Part.ks(p), V.Part.s(old))
      {\{True: h3 => (+t2 = V.Tried.small(js, t); {\{V.Told: +y => xs => \{Starts: +hs2 => +le2 => +ep2 => +hk2 => _ => shown_after(xs, V.Tried.heard(y, V.Job.again(j, t2), t2), s, ks, open, over, ends(y, V.Job.again(j, t2), t2, s, ks, open, over, hs2, le2, ep2, hk2)); \{}}; \{}} : @x2: V.Told -> @h2: Starts<V.Job.again(j, t2), t2, s, ks, open> -> After<ks, open, over, s, V.Tried.told(x2, V.Job.again(j, t2), t2)>}(V.Job.told(V.Job.again(j, t2), V.Tried.x(t2)), small_starts(js, j, t, s, ks, open, h3))); \{False: \{Starts: +hs => +le => +ep => +hk => _ => ends(V.Job.heard(j, V.Tried.x(t)), j, t, s, ks, open, over, hs, le, ep, hk); \{}}; \{}}} : @few2: Bool -> @h4: Starts<j, t, s, ks, open> -> After<ks, open, over, s, V.Tried.few(few2, js, j, t)>}(V.Names.few(js, step, V.Part.ks(p)), h)

# The work of a page
# ------------------

def Part.held(+ks: Names(), x: Sh.Shelf) -> Data:
  {Y.Names.in(ks, V.Part.s(V.Names.part(ks, x))) == True{} : Bool}

# a run of the core that stays settles the question, or leaves a failure at the step s. hl: a letter for each def of the run,
# hf: each index fits, hc: each name of the question is a def of the run that was not accepted before, or known already
def kept_ends(+bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>,
  hl: Kk.Len(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs), hf: Kk.Fits.All(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), 0n),
  hc: Kk.Cover(ks, V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), V.Tried.parts(t), V.Tried.ones(t))) ->
  After<ks, open, over, s, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t)>:
  match t h:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} Starts{+hs, +le, _, _, _}:
      {\{V.Heard: \{Nil: +w3259 => +eh2 => (+os2 = V.Ones.kept(V.Kept.book(V.Job.asked(j), x), bs, V.Part.s(V.Job.old(j)), os); After.done{settled_all(V.Known.all(ks, ps, os2), x, fs, ks, open, over, Kk.kept_known(ks, ps, V.Kept.book(V.Job.asked(j), x), bs, V.Part.s(V.Job.old(j)), os, hl, hf, Equal.cong(V.Heard, List<&2, V.Why>, y => Sp.Heard.why(y), V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}), V.Heard{Nil{}, w3259}, eh2), hc))}); \{Con: +y => +ys => _ => +eh2 => After.more{ends_more(j, Con{y, ys}, False{}, fs, s, ks, V.Names.part(ks, x), open, hs, le)}; \{}}}; \{}} : @h2: V.Heard -> @+eh2: {V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}) == h2 : V.Heard} -> After<ks, open, over, s, V.Tried.kept.heard(h2, j, V.Tried{w, x, ps, V.Ones.kept(V.Kept.book(V.Job.asked(j), x), bs, V.Part.s(V.Job.old(j)), os), fs, rs, g})>}(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}), {==})

def runs_x(t: V.Tried, -runs: List<&2, V.Run>) -> {V.Tried.x(Runs(t, runs)) == V.Tried.x(t) : Sh.Shelf}:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      {==}

def serves_job(j: V.Job, -left: Nat, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), h: {V.Run.serves(V.Run{j, left}, step, ks, c, open) == True{} : Bool}) -> Sp.And<Le(step, Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}>:
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +h = h
      +j = {V.Job{asked, p, old, b, choices, fit} : V.Job}
      +sv = V.Job.serves(j, ks, c, open)
      +on = Bool.or(Bool.not(V.Job.stays(j)), V.Names.same(asked, ks))
      Sp.And{K.and.l(Nat.is_le(step, b), Bool.and(sv, on), h), K.and.l(sv, on, K.and.r(Nat.is_le(step, b), Bool.and(sv, on), h))}

# a run that serves the names, and is one of the core that stays, asks for them alone
def serves_stays(j: V.Job, -left: Nat, +step: Nat, +ks: Names(), +c: V.Part, +open: Names(), h: {V.Run.serves(V.Run{j, left}, step, ks, c, open) == True{} : Bool}) ->
  {Bool.or(Bool.not(V.Job.stays(j)), V.Names.same(V.Job.asked(j), ks)) == True{} : Bool}:
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +h = h
      +j = {V.Job{asked, p, old, b, choices, fit} : V.Job}
      +sv = V.Job.serves(j, ks, c, open)
      +on = Bool.or(Bool.not(V.Job.stays(j)), V.Names.same(asked, ks))
      K.and.r(sv, on, K.and.r(Nat.is_le(step, b), Bool.and(sv, on), h))

# n pays for each run of the part c
def Big(-n: Nat, -c: V.Part) -> Type:
  @+m: Nat -> {N.fits(32n, m) == True{} : Bool} -> Le(m, Pc.Units(c)) -> Le(m, n)

def All(n: Nat, t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, fits: Unit -> Bool, st: V.Stay) -> V.Tried:
  Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.all(n, t, i, names, over, [q], ag, fits, st)))

# How far the question is: settled, or it has a failure with the step s - 1
# -------------------------------------------------------------------------

type Stage<-ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, -t: V.Tried> is Data:
  Stage.done{h: Settled(ks, open, over, t)}
  Stage.at{h: Kept(s, ks, open, t)}

# one page takes it one step further
# a page after a stage that was not settled
def stage_of(-ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, -t2: V.Tried, a: After<ks, open, over, s, t2>) -> Stage<ks, open, over, 1n+s, t2>:
  match a:
    case After.done{h}:
      Stage.done{h}
    case After.more{h}:
      Stage.at{h}

# The work, with the core that stays, for any use of it
# -----------------------------------------------------
#
# The core that stays is linear, so a lemma of the work that sits next to another one gives the work y itself to its
# use R, with what it says of the last state of y (P). ./checks_inv.bend gives the stage in this form

def By(-P: V.Tried -> Data, e: V.Worked & V.Stay) -> Type:
  @-R: (V.Worked & V.Stay -> Type) -> (@y: V.Worked & V.Stay -> P(Worked.t(Pair.fst(V.Worked, V.Stay, y))) -> R(y)) -> R(e)
