import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../spec.bend as D
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../impl.bend as Cr
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_price.bend as Pc
import ./checks_kept.bend as Kk
import ./solver_every.bend as E
import ./store_grow.bend as Gr
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./ones_known.bend as Ok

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
      K.ft(Sp.And<{True{} == False{} : Bool}, {b == False{} : Bool}>, h)
    case False{} True{} _:
      K.ft(Sp.And<{Bool.and(fit, any) == False{} : Bool}, {b == False{} : Bool}>, h)
    case False{} False{} True{}:
      Sp.And{{==}, h}
    case False{} False{} False{}:
      Sp.And{{==}, h}

def near_no(fs: Fs(), +ks: Names(), +c: V.Part, +open: Names(), +h: {V.Fails.near(fs, ks) == False{} : Bool}) -> {V.Fails.step(fs, ks, c, open) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, +sure}, +rest}:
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

def look_done(done: Bool, +ks: Names(), +s: Nat) -> Look<V.Want.if(done, ks, s, Nil{}), ks, s>:
  match done:
    case True{}:
      Look.none{{==}}
    case False{}:
      Look.one{s, {==}, K.le.refl(s)}

def look_near(near: Bool, +more: Bool, +x: Sh.Shelf, +fs: Fs(), +ks: Names(), +open: Names(), en: {V.Fails.near(fs, ks) == near : Bool}) ->
  Look<V.Want.read(False{}, near, more, x, fs, ks, open, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>:
  match near:
    case True{}:
      +c = V.Names.part(ks, x)
      look_done(Bool.or(V.Fails.clear(fs, ks, c), V.Fails.are_done(more, fs, ks, c, open)), ks, V.Fails.step(fs, ks, c, open))
    case False{}:
      Look.one{0n, {==}, (%Equal.sym(Nat, V.Fails.step(fs, ks, V.Names.part(ks, x), open), 0n, near_no(fs, ks, V.Names.part(ks, x), open, en)) : Le(_, 0n); {==})}

def look_if(proven: Bool, enough: Bool, +more: Bool, +x: Sh.Shelf, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, ee: {V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)) == enough : Bool}) ->
  Look<V.Want.look(proven, more, x, fs, ks, open, over, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>:
  match proven enough:
    case True{} _:
      Look.none{{==}}
    case False{} True{}:
      %Equal.sym(Bool, V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), True{}, ee) : Look<V.Want.read(_, V.Fails.near(fs, ks), more, x, fs, ks, open, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>
      Look.none{{==}}
    case False{} False{}:
      %Equal.sym(Bool, V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), False{}, ee) : Look<V.Want.read(_, V.Fails.near(fs, ks), more, x, fs, ks, open, Nil{}), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>
      look_near(V.Fails.near(fs, ks), more, x, fs, ks, open, {==})

def look(+more: Bool, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>) -> Look<Wanted(more, x, ps, os, fs, ks, open, over), ks, V.Fails.step(fs, ks, V.Names.part(ks, x), open)>:
  look_if(V.Known.all(ks, ps, os), V.Fails.enough(more, fs, ks, Y.Names.meet(ks, over)), more, x, fs, ks, open, over, {==})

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

def take_if(b: Bool, +r: V.Run, -rest: List<&2, V.Run>, t: V.Taken, -x: Sh.Shelf, +ks: Names(), +c: V.Part, +open: Names(), +step: Nat, h: {b == True{} : Bool} -> Fit(x, ks, c, open, step, r), g: Good(x, ks, c, open, step, t)) -> Good(x, ks, c, open, step, V.Taken.if(b, r, rest, t)):
  match b t:
    case True{} V.Taken{s, more}:
      h({==})
    case False{} V.Taken{s, more}:
      g

def good_cost(t: V.Taken, -x: Sh.Shelf, -ks: Names(), -c: V.Part, -open: Names(), -step: Nat, g: Good(x, ks, c, open, step, t)) -> Le(V.Run.left(V.Taken.r(t)), Pc.Units(c)):
  match t g:
    case V.Taken{r, _} Sp.And{Sp.And{_, l}, _}:
      l

def take_good(rs: List<&2, V.Run>, -x: Sh.Shelf, +ks: Names(), +c: V.Part, +open: Names(), +step: Nat, +new: V.Run, hs: Sp.Every(V.Run, rs, r => Waits(x, r)), hn: Fit(x, ks, c, open, step, new)) -> Good(x, ks, c, open, step, V.Runs.take(rs, step, ks, c, open, new)):
  match rs hs:
    case Nil{} _:
      hn
    case Con{+r, +rest} Sp.And{hr, hrest}:
      +t = V.Runs.take(rest, step, ks, c, open, new)
      +g = {take_good(rest, x, ks, c, open, step, new, hrest, hn) : Good(x, ks, c, open, step, t)}
      take_if(V.Run.is_less(r, step, ks, c, open, V.Run.left(V.Taken.r(t))), r, rest, t, x, ks, c, open, step,
        +e => (Sp.And{Sp.And{hr, K.le.trans(V.Run.left(r), V.Run.left(V.Taken.r(t)), Pc.Units(c), K.and.r(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(t))), e), good_cost(t, x, ks, c, open, step, g))},
          K.and.l(V.Run.serves(r, step, ks, c, open), Nat.is_le(V.Run.left(r), V.Run.left(V.Taken.r(t))), e)}), g)

# For one question it is the run for its names, or one that waits and serves them
# -------------------------------------------------------------------------------

def fit_same(j: V.Job, +ks: Names(), +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, e: {j == V.Job.of(ks, step, i, x, ps, os) : V.Job}) -> {V.Job.fit(j, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}:
  match j:
    case V.Job{asked, p, old, b, choices, True{}}:
      e
    case V.Job{_, _, _, _, _, False{}}:
      {==}

def Names.is_nil(ks: Names()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

type Plain<-plain: Names(), -ks: Names()> is Data:
  Plain.none{e: {plain == Nil{} : Names()}}
  Plain.same{e: {plain == ks : Names()}}

def plain_same(plain: Names(), j: V.Job, +ks: Names(), +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, e: {j == V.Job.of(ks, step, i, x, ps, os) : V.Job}, h: Plain<plain, ks>) ->
  {V.Job.plain(plain, j, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}:
  match plain h:
    case Nil{} _:
      fit_same(j, ks, step, i, x, ps, os, e)
    case Con{+k, +rest} Plain.none{ek}:
      K.ff({V.Job.plain(Con{k, rest}, j, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}, Equal.cong(Names(), Bool, y => Names.is_nil(y), Con{k, rest}, Nil{}, ek))
    case Con{+k, +rest} Plain.same{ek}:
      fit_same(V.Job.of(Con{k, rest}, step, i, x, ps, os), ks, step, i, x, ps, os, Equal.cong(Names(), V.Job, y => V.Job.of(y, step, i, x, ps, os), Con{k, rest}, ks, ek))

def pick_same(j: V.Job, plain: Unit -> Names(), +ks: Names(), +step: Nat, +i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, e: {j == V.Job.of(ks, step, i, x, ps, os) : V.Job}, h: Plain<plain(Unit{}), ks>) ->
  {V.Job.pick(j, plain, ks, step, i, x, ps, os) == V.Job.of(ks, step, i, x, ps, os) : V.Job}:
  match j:
    case V.Job{asked, p, old, b, Nil{}, True{}}:
      e
    case V.Job{+asked, +p, +old, +b, Con{+y, +ys}, +f}:
      plain_same(plain(Unit{}), V.Job{asked, p, old, b, Con{y, ys}, f}, ks, step, i, x, ps, os, e, h)
    case V.Job{+asked, +p, +old, +b, Nil{}, False{}}:
      plain_same(plain(Unit{}), V.Job{asked, p, old, b, Nil{}, False{}}, ks, step, i, x, ps, os, e, h)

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

def or_true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def run_same(j: V.Job, -left: Nat, +ks: Names(), +step: Nat, +c: V.Part, +open: Names(), +hs: {V.Names.same(Job.asked(j), ks) == True{} : Bool}, hl: Le(step, Job.step(j))) -> {V.Run.serves(V.Run{j, left}, step, ks, c, open) == True{} : Bool}:
  match j:
    case V.Job{+asked, +p, +old, +b, +choices, +fit}:
      +rest = Bool.and(fit, Bool.and(Y.Names.in(ks, V.Part.s(p)), Bool.or(Bool.not(V.Choices.any(choices)), V.Part.meets(c, open))))
      +stays = Bool.not(V.Job.stays(V.Job{asked, p, old, b, choices, fit}))
      K.and.i(Nat.is_le(step, b), Bool.and(Bool.or(V.Names.same(asked, ks), rest), Bool.or(stays, V.Names.same(asked, ks))), hl,
        K.and.i(Bool.or(V.Names.same(asked, ks), rest), Bool.or(stays, V.Names.same(asked, ks)),
          (%Equal.sym(Bool, V.Names.same(asked, ks), True{}, hs) : {Bool.or(_, rest) == True{} : Bool}; {==}),
          (%Equal.sym(Bool, V.Names.same(asked, ks), True{}, hs) : {Bool.or(stays, _) == True{} : Bool}; or_true(stays))))

# the new run serves
def new_fit(+ks: Names(), +step: Nat, i: D.Instance, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +open: Names()) -> Fit(x, ks, V.Names.part(ks, x), open, step, V.Run.of(V.Job.of(ks, step, i, x, ps, os))):
  match i:
    case D.Instance{+book, +holes}:
      +c = V.Names.part(ks, x)
      +j = V.Job.of(ks, step, D.Instance{book, holes}, x, ps, os)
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

def taken(k: V.Taken, -s: Nat, +step: Nat, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ks: Names(), +open: Names(), -out: Data,
  le: Le(s, step), h: Good(x, ks, V.Names.part(ks, x), open, step, k)) -> Began<V.Work.taken(k, w, x, ps, os, fs, g), Tr(w, x, ps, os, fs, rs, g), ks, open, s, out>:
  match k:
    case V.Taken{+r, +runs}:
      Began.run{step, runs, r, {==}, le, h}

def best(i: D.Instance, +ks: Names(), +step: Nat, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +rs: List<&2, V.Run>, hs: Sp.Every(V.Run, rs, r => Waits(x, r))) ->
  Good(x, ks, V.Names.part(ks, x), Sl.Instance.open(i), step, V.Runs.best(rs, step, V.Job.of(ks, step, i, x, ps, os), Sl.Instance.open(i))):
  match i:
    case D.Instance{+book, +open}:
      take_good(rs, x, ks, V.Names.part(ks, x), open, step, V.Run.of(V.Job.of(ks, step, D.Instance{book, open}, x, ps, os)), hs, new_fit(ks, step, D.Instance{book, open}, x, ps, os, open))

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
  taken(V.Runs.best(rs, st, V.Job.of(ks, st, i, x, ps, os), Sl.Instance.open(i)), s, st, w, x, ps, os, fs, rs, g, ks, Sl.Instance.open(i), out, K.le.trans(s, step, st, le, max_l(step, 0n)), best(i, ks, st, x, ps, os, rs, hs))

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

def then_of(ws: List<&2, V.Want>, ws2: List<&2, V.Want>, -wa: List<&2, V.Want>, -wb: List<&2, V.Want>, ea: {wa == ws : List<&2, V.Want>}, eb: {wb == ws2 : List<&2, V.Want>}, +s: Nat, +i: D.Instance, +over: Nm.Trie<Bool>, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>,
  +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ks: Names(), a: Look<ws, ks, s>, b: Look<ws2, ks, s>, hs: Sp.Every(V.Run, rs, r => Waits(x, r))) ->
  Began<V.Work.then(Bool.or(V.Wants.any(ws), False{}), ws, u => ws2, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>>:
  match a b:
    case Look.one{+step, +e, +le} _:
      %Equal.sym(List<&2, V.Want>, ws, [V.Want{ks, step}], e) :
        Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u => ws2, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>>
      want_one(s, step, i, over, w, x, ps, os, fs, rs, g, ks, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>, le, hs)
    case Look.none{+e} Look.one{+step, +f, +le}:
      %Equal.sym(List<&2, V.Want>, ws, Nil{}, e) :
        Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u => ws2, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>>
      %Equal.sym(List<&2, V.Want>, ws2, [V.Want{ks, step}], f) :
        Began<V.Work.want(_, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>>
      want_one(s, step, i, over, w, x, ps, os, fs, rs, g, ks, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>, le, hs)
    case Look.none{+e} Look.none{+f}:
      %Equal.sym(List<&2, V.Want>, ws, Nil{}, e) :
        Began<V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u => ws2, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>>
      %Equal.sym(List<&2, V.Want>, ws2, Nil{}, f) :
        Began<V.Work.want(_, i, over, w, x, ps, os, fs, rs, g), Tr(w, x, ps, os, fs, rs, g), ks, Sl.Instance.open(i), s, Sp.And<{wa == Nil{} : List<&2, V.Want>}, {wb == Nil{} : List<&2, V.Want>}>>
      Began.idle{{==}, Sp.And{Equal.trans(List<&2, V.Want>, wa, ws, Nil{}, ea, e), Equal.trans(List<&2, V.Want>, wb, ws2, Nil{}, eb, f)}}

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
      then_of(a, b, a, b, {==}, {==}, s, i, over, w, x, ps, os, fs, rs, g, ks, look(False{}, x, ps, os, fs, ks, open, over), look(True{}, x, ps, os, fs, ks, open, over), hs)

def settled_idle(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), h: Settled(ks, Sl.Instance.open(i), over, t)) -> {Wo(t, i, names, over, q, ag) == V.Work.idle{t} : V.Work}:
  match t ag h:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} True{} Sp.And{ha, hb}:
      +open = Sl.Instance.open(i)
      +a = Wanted(False{}, x, ps, os, fs, ks, open, over)
      +b = Wanted(True{}, x, ps, os, fs, ks, open, over)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), Nil{}, Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), a, Nil{}, wanted_is(False{}, i, names, over, q, ag, x, ps, os, fs, ks, ea), ha)) :
        {V.Work.then(Bool.or(V.Wants.any(_), False{}), _, u => V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g) == V.Work.idle{Tr(w, x, ps, os, fs, rs, g)} : V.Work}
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), Nil{}, Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), b, Nil{}, wanted_is(True{}, i, names, over, q, ag, x, ps, os, fs, ks, ea), hb)) :
        {V.Work.want(_, i, over, w, x, ps, os, fs, rs, g) == V.Work.idle{Tr(w, x, ps, os, fs, rs, g)} : V.Work}
      {==}
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} False{} Sp.And{ha, _}:
      +open = Sl.Instance.open(i)
      %Equal.sym(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), Nil{}, Equal.trans(List<&2, V.Want>, V.Wants.of([q], names, False{}, x, ps, os, fs, open, over), Wanted(False{}, x, ps, os, fs, ks, open, over), Nil{}, wanted_is(False{}, i, names, over, q, False{}, x, ps, os, fs, ks, ea), ha)) :
        {V.Work.then(Bool.or(V.Wants.any(_), True{}), _, u => V.Wants.of([q], names, True{}, x, ps, os, fs, open, over), i, over, w, x, ps, os, fs, rs, g) == V.Work.idle{Tr(w, x, ps, os, fs, rs, g)} : V.Work}
      {==}

def go_idle(n: Nat, +t: V.Tried, -i: D.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -again: Bool, -st: V.Stay) -> {Pair.fst(V.Worked, V.Stay, V.Work.go(n, V.Work.idle{t}, i, names, over, qs, again, st)) == V.Worked{n, t} : V.Worked}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# The core hears of a run when it is paid
# ---------------------------------------

# st: the core that stays. It is linear: a lemma passes it on once, and splits it where the run asks it
def Go(n: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, st: V.Stay) -> V.Worked:
  Pair.fst(V.Worked, V.Stay, V.Work.go(n, w, i, names, over, [q], ag, st))

# the work of m more units after a run that left the world and the core r
def Then(m: Nat, r: V.Tried & V.Stay, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool) -> V.Worked:
  Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(r, i, names, over, [q], ag), w => st => V.Work.go(m, w, i, names, over, [q], ag, st)))

def pay(n: Nat, left: Nat, +j: V.Job, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, -st: V.Stay, -R: V.Worked -> Type, hn: Le(1n, n), +hl: Le(left, n),
  k: @m: Nat -> R(Then(m, V.Tried.go(j, t, st), i, names, over, q, ag))) -> R(Go(n, V.Work.run{t, V.Run{j, left}}, i, names, over, q, ag, st)):
  match n left:
    case 0n _:
      K.ff(R(Go(0n, V.Work.run{t, V.Run{j, left}}, i, names, over, q, ag, st)), hn)
    case 1n+m 0n:
      k(m)
    case 1n+m 1n:
      k(m)
    case 1n++m 1n+(1n++l):
      pay(m, 1n+l, j, t, i, names, over, q, ag, st, R, K.le.trans(1n, 1n+l, m, K.le.of_zero(l), hl), hl, k)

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

def shown_keep(-xs: List<&2, V.Shown>, t: V.Tried, -k: Nat, -ks: Names(), -open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.shown(xs, t)):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      h

def told_keep(x: V.Told, +j: V.Job, +t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.told(x, j, t)):
  match x:
    case V.Told{+y, xs}:
      shown_keep(xs, V.Tried.heard(y, j, t), k, ks, open, heard_keep(y, j, t, k, ks, open, h))

def small_keep(-js: Names(), t: V.Tried, -k: Nat, -ks: Names(), -open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.small(js, t)):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      h

def few_keep(few: Bool, +js: Names(), +j: V.Job, +t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.few(few, js, j, t)):
  match few:
    case True{}:
      +t2 = V.Tried.small(js, t)
      +j2 = V.Job.again(j, t2)
      told_keep(V.Job.told(j2, V.Tried.x(t2)), j2, t2, k, ks, open, small_keep(js, t, k, ks, open, h))
    case False{}:
      heard_keep(V.Job.heard(j, V.Tried.x(t)), j, t, k, ks, open, h)

def run_keep(j: V.Job, +t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.run(j, t)):
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +js = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few_keep(V.Names.few(js, step, V.Part.ks(p)), js, V.Job{asked, p, old, step, choices, fit}, t, k, ks, open, h)

def Works(+k: Nat, +ks: Names(), +open: Names(), w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Kept(k, ks, open, t)
    case V.Work.run{t, _}:
      Kept(k, ks, open, t)

def taken_keep(k0: V.Taken, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +g: Nm.Trie<V.Glance>, +k: Nat, +ks: Names(), +open: Names(),
  h: Le(k, V.Fails.step(fs, ks, V.Names.part(ks, x), open))) -> Works(k, ks, open, V.Work.taken(k0, w, x, ps, os, fs, g)):
  match k0:
    case V.Taken{r, runs}:
      h

def want_keep(ws: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +k: Nat, +ks: Names(), +open: Names(),
  h: Le(k, V.Fails.step(fs, ks, V.Names.part(ks, x), open))) -> Works(k, ks, open, V.Work.want(ws, i, over, w, x, ps, os, fs, rs, g)):
  match ws:
    case Nil{}:
      h
    case Con{V.Want{+js, +step}, +rest}:
      +st = Nat.max(step, V.Wants.step(rest))
      +ws = {Con{V.Want{js, step}, rest} : List<&2, V.Want>}
      taken_keep(V.Runs.best(rs, st, V.Job.pick(V.Job.of(V.Wants.names(ws), st, i, x, ps, os), u => V.Wants.plain(ws, over), js, st, i, x, ps, os), Sl.Instance.open(i)), w, x, ps, os, fs, g, k, ks, open, h)

def then_keep(first: Bool, +ws: List<&2, V.Want>, +ws2: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +k: Nat, +ks: Names(), +open: Names(),
  h: Le(k, V.Fails.step(fs, ks, V.Names.part(ks, x), open))) -> Works(k, ks, open, V.Work.then(first, ws, u => ws2, i, over, w, x, ps, os, fs, rs, g)):
  match first:
    case True{}:
      want_keep(ws, i, over, w, x, ps, os, fs, rs, g, k, ks, open, h)
    case False{}:
      want_keep(ws2, i, over, w, x, ps, os, fs, rs, g, k, ks, open, h)

def of_keep(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t)) -> Works(k, ks, open, Wo(t, i, names, over, q, ag)):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +ws = V.Wants.of([q], names, False{}, x, ps, os, fs, Sl.Instance.open(i), over)
      then_keep(Bool.or(V.Wants.any(ws), Bool.not(ag)), ws, V.Wants.of([q], names, True{}, x, ps, os, fs, Sl.Instance.open(i), over), i, over, w, x, ps, os, fs, rs, g, k, ks, open, h)

def Worked.t(w: V.Worked) -> V.Tried:
  match w:
    case V.Worked{_, t}:
      t

def kept_heard_keep(h: V.Heard, +j: V.Job, t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h0: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.kept.heard(h, j, t)):
  match h t:
    case V.Heard{Nil{}, _} V.Tried{_, _, _, _, _, _, _}:
      h0
    case V.Heard{Con{+y, +ys}, _} V.Tried{_, +x, _, _, +fs, _, _}:
      +c = V.Names.part(ks, x)
      +f = {V.Failed{j, Con{y, ys}, False{}} : V.Failed}
      K.le.trans(k, V.Fails.step(fs, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open), h0, add_keep(fs, f, ks, c, open))

def kept_of_keep(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried, +k: Nat, +ks: Names(), +open: Names(), h0: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.kept.of(ds, bs, j, t)):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      kept_heard_keep(V.Heard.of(ds, bs, 0n, Nil{}, True{}), j, V.Tried{w, x, ps, V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j)), os), fs, rs, g}, k, ks, open, h0)

def kept_keep(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t), ih: @w: V.Work -> @st: V.Stay -> @h: Works(k, ks, open, w) -> Kept(k, ks, open, Worked.t(Go(m, w, i, names, over, q, ag, st)))) ->
  Kept(k, ks, open, Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, [q], ag), w => st => V.Work.go(m, w, i, names, over, [q], ag, st))))):
  match r:
    case (+bs, c):
      ih(Wo(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, q, ag), V.Stay.kept{c, at}, of_keep(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, q, ag, k, ks, open, kept_of_keep(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t, k, ks, open, h)))

def ran_keep(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t), ih: @w: V.Work -> @st: V.Stay -> @h: Works(k, ks, open, w) -> Kept(k, ks, open, Worked.t(Go(m, w, i, names, over, q, ag, st)))) ->
  Kept(k, ks, open, Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, [q], ag), w => st => V.Work.go(m, w, i, names, over, [q], ag, st))))):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      kept_keep(V.Kept.job(j, V.Tried.x(t), at, c), j, t, at, m, i, names, over, q, ag, k, ks, open, h, ih)
    case True{} V.Stay.none{}:
      ih(Wo(V.Tried.run(j, t), i, names, over, q, ag), V.Stay.none{}, of_keep(V.Tried.run(j, t), i, names, over, q, ag, k, ks, open, run_keep(j, t, k, ks, open, h)))
    case False{} st:
      ih(Wo(V.Tried.run(j, t), i, names, over, q, ag), st, of_keep(V.Tried.run(j, t), i, names, over, q, ag, k, ks, open, run_keep(j, t, k, ks, open, h)))

def pay_keep(r: V.Run, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t), ih: @w: V.Work -> @st: V.Stay -> @h: Works(k, ks, open, w) -> Kept(k, ks, open, Worked.t(Go(m, w, i, names, over, q, ag, st)))) -> Kept(k, ks, open, Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.paid(V.Work.pay(r, t, i, names, over, [q], ag, st), w => st => V.Work.go(m, w, i, names, over, [q], ag, st))))):
  match r:
    case V.Run{+j, 0n}:
      ran_keep(V.Job.stays(j), j, t, st, m, i, names, over, q, ag, k, ks, open, h, ih)
    case V.Run{+j, 1n}:
      ran_keep(V.Job.stays(j), j, t, st, m, i, names, over, q, ag, k, ks, open, h, ih)
    case V.Run{+j, 1n+(1n+(+l))}:
      ih(V.Work.run{t, V.Run{j, 1n+l}}, st, h)

def wait_keep(t: V.Tried, -r: V.Run, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t)) -> Kept(k, ks, open, V.Tried.wait(t, r)):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      h

def go_keep(+n: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, st: V.Stay, +k: Nat, +ks: Names(), +open: Names(), h: Works(k, ks, open, w)) -> Kept(k, ks, open, Worked.t(Go(n, w, i, names, over, q, ag, st))):
  match n w:
    case 0n V.Work.idle{t}:
      h
    case 1n+_ V.Work.idle{t}:
      h
    case 0n V.Work.run{+t, r}:
      wait_keep(t, r, k, ks, open, h)
    case 1n+m V.Work.run{+t, +r}:
      pay_keep(r, t, st, m, i, names, over, q, ag, k, ks, open, h, +w => st => h => go_keep(m, w, i, names, over, q, ag, st, k, ks, open, h))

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
      K.ff({Nil{} == Con{k, b} : Names()}, h)
    case Con{+j, +a} Nil{}:
      K.ff({Con{j, a} == Nil{} : Names()}, h)

def in_all(ks: Names(), +p: V.Part, +rest: List<&2, V.Part>, +h: {Y.Names.in(ks, V.Part.s(p)) == True{} : Bool}) -> {V.Parts.all(ks, Con{p, rest}) == True{} : Bool}:
  match ks p:
    case Nil{} _:
      {==}
    case Con{+k, +more} V.Part{+js, +s}:
      K.and.i(Bool.or(Y.Marks.has(k, s), V.Parts.has(rest, k)), V.Parts.all(more, Con{V.Part{js, s}, rest}),
        (%Equal.sym(Bool, Y.Marks.has(k, s), True{}, K.and.l(Y.Marks.has(k, s), Y.Names.in(more, s), h)) : {Bool.or(_, V.Parts.has(rest, k)) == True{} : Bool}; {==}),
        in_all(more, V.Part{js, s}, rest, K.and.r(Y.Marks.has(k, s), Y.Names.in(more, s), h)))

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
      K.ff(Sp.And<{V.Want.look(False{}, False{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(False{}, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>, e)

def one_le(j: V.Job, -why: List<&2, V.Why>, -sure: Bool, +s: Nat, +ks: Names(), +c: V.Part, +open: Names(), h: {V.Job.serves(j, ks, c, open) == True{} : Bool}, le: Le(s, Job.step(j))) -> Le(1n+s, One(V.Failed{j, why, sure}, ks, c, open)):
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      %Equal.sym(Bool, V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open), True{}, h) : Le(1n+s, V.Nat.if(_, 1n+step, 0n))
      le

def ends_more(+j: V.Job, +why: List<&2, V.Why>, +sure: Bool, +fs: Fs(), +s: Nat, +ks: Names(), +c: V.Part, +open: Names(), h: {V.Job.serves(j, ks, c, open) == True{} : Bool}, le: Le(s, Job.step(j))) -> Le(1n+s, V.Fails.step(V.Fails.add(fs, V.Failed{j, why, sure}), ks, c, open)):
  +f = {V.Failed{j, why, sure} : V.Failed}
  K.le.trans(1n+s, One(f, ks, c, open), V.Fails.step(V.Fails.add(fs, f), ks, c, open), one_le(j, why, sure, s, ks, c, open, h, le), add_new(fs, f, ks, c, open))

def job_p(j: V.Job) -> {Job.part(j) == V.Job.p(j) : V.Part}:
  match j:
    case V.Job{_, _, _, _, _, _}:
      {==}

def ends(h: V.Heard, +j: V.Job, t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +hs: {V.Job.serves(j, ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, +le: Le(s, Job.step(j)), +ep: {Job.part(j) == V.Names.part(Job.asked(j), V.Tried.x(t)) : V.Part},
  +hk: {Y.Names.in(ks, V.Part.s(V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}) -> After<ks, open, over, s, V.Tried.heard(h, j, t)>:
  match h t:
    case V.Heard{Nil{}, True{}} V.Tried{_, +x, +ps, +os, +fs, _, _}:
      +p = V.Job.p(j)
      After.done{settled_all(V.Known.all(ks, V.Parts.add(p, ps), os), x, fs, ks, open, over, Ok.parts_known(ks, V.Parts.add(p, ps), os, in_all(ks, p, V.Parts.out(ps, p), (%job_p(j) : {Y.Names.in(ks, V.Part.s(_)) == True{} : Bool}; job_holds(j, x, ks, V.Names.part(ks, x), open, ep, hs, hk)))))}
    case V.Heard{Nil{}, False{}} V.Tried{_, +x, _, _, +fs, _, _}:
      After.more{ends_more(j, Nil{}, False{}, fs, s, ks, V.Names.part(ks, x), open, hs, le)}
    case V.Heard{Con{+y, +ys}, +sure} V.Tried{_, +x, _, _, +fs, _, _}:
      After.more{ends_more(j, Con{y, ys}, sure, fs, s, ks, V.Names.part(ks, x), open, hs, le)}

# what the shown defs tell keeps each name known
def stands_read(o: Maybe<&2, On.One>, -shown: Names()) -> {On.One.stands(Some{On.One.read(o, shown)}) == On.One.stands(o) : Bool}:
  match o:
    case Some{On.One{_, _, _}}:
      {==}
    case Some{On.One.kept{}}:
      {==}
    case None{}:
      {==}

# a read of the bodies of k keeps each 1 that stands
def has_read_if(b: Bool, +ones: Nm.Trie<On.One>, +k: List<&2, Word(8n)>, +shown: Names(), +j: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}) ->
  {On.Ones.has(On.Ones.read(ones, k, shown), j) == On.Ones.has(ones, j) : Bool}:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {On.Ones.has(On.Ones.read(ones, k, shown), _) == On.Ones.has(ones, _) : Bool}
      +o = Nm.Trie.get(On.One, k, ones)
      Equal.trans(Bool, On.Ones.has(On.Ones.read(ones, k, shown), k), On.One.stands(Some{On.One.read(o, shown)}), On.One.stands(o),
        Equal.cong(Maybe<&2, On.One>, Bool, m => On.One.stands(m), Nm.Trie.get(On.One, k, On.Ones.read(ones, k, shown)), Some{On.One.read(o, shown)}, Np.get.same(On.One, k, Some{On.One.read(o, shown)}, ones)),
        stands_read(o, shown))
    case False{}:
      Equal.cong(Maybe<&2, On.One>, Bool, m => On.One.stands(m), Nm.Trie.get(On.One, j, On.Ones.read(ones, k, shown)), Nm.Trie.get(On.One, j, ones),
        Np.get.other(On.One, j, k, Some{On.One.read(Nm.Trie.get(On.One, k, ones), shown)}, ones, e))

def known_read_one(ks: Names(), +ps: List<&2, V.Part>, +ones: Nm.Trie<On.One>, +k: List<&2, Word(8n)>, +shown: Names()) -> {V.Known.all(ks, ps, On.Ones.read(ones, k, shown)) == V.Known.all(ks, ps, ones) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      %Equal.sym(Bool, On.Ones.has(On.Ones.read(ones, k, shown), j), On.Ones.has(ones, j), has_read_if(Sd.Name.is_eq(j, k), ones, k, shown, j, {==})) : {Bool.and(Bool.or(V.Parts.has(ps, j), _), V.Known.all(rest, ps, On.Ones.read(ones, k, shown))) == V.Known.all(Con{j, rest}, ps, ones) : Bool}
      %Equal.sym(Bool, V.Known.all(rest, ps, On.Ones.read(ones, k, shown)), V.Known.all(rest, ps, ones), known_read_one(rest, ps, ones, k, shown)) : {Bool.and(Bool.or(V.Parts.has(ps, j), On.Ones.has(ones, j)), _) == V.Known.all(Con{j, rest}, ps, ones) : Bool}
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
      K.ff(Sp.And<{V.Want.look(False{}, False{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}, {V.Want.look(False{}, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}>, ab({==}))

def shown_after(+xs: List<&2, V.Shown>, t: V.Tried, -s: Nat, +ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, h: After<ks, open, over, s, t>) -> After<ks, open, over, s, V.Tried.shown(xs, t)>:
  match t h:
    case V.Tried{_, +x, +ps, +os, +fs, _, _} After.done{y}:
      After.done{settled_known(V.Known.all(ks, ps, os), V.Known.all(ks, ps, V.Ones.read(xs, os)), x, fs, ks, open, over, e => read_known(xs, ks, ps, os, e), y)}
    case V.Tried{_, _, _, _, _, _, _} After.more{x}:
      After.more{x}

# what the run of a job for the defs ks starts from
type Starts<-j: V.Job, -t: V.Tried, -s: Nat, -ks: Names(), -open: Names()> is Data:
  Starts{hs: {V.Job.serves(j, ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, le: Le(s, Job.step(j)), ep: {Job.part(j) == V.Names.part(Job.asked(j), V.Tried.x(t)) : V.Part},
    hk: {Y.Names.in(ks, V.Part.s(V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}, hst: {Bool.or(Bool.not(V.Job.stays(j)), V.Names.same(V.Job.asked(j), ks)) == True{} : Bool}}

def told_ends(x: V.Told, +j: V.Job, +t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>) -> After<ks, open, over, s, V.Tried.told(x, j, t)>:
  match x h:
    case V.Told{+y, xs} Starts{+hs, +le, +ep, +hk, _}:
      shown_after(xs, V.Tried.heard(y, j, t), s, ks, open, over, ends(y, j, t, s, ks, open, over, hs, le, ep, hk))

def ask_ends(+j: V.Job, +t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>) -> After<ks, open, over, s, V.Tried.ask(j, t)>:
  told_ends(V.Job.told(j, V.Tried.x(t)), j, t, s, ks, open, over, h)

def small_starts(-js: Names(), j: V.Job, t: V.Tried, -s: Nat, -ks: Names(), -open: Names(), h: Starts<j, t, s, ks, open>) -> Starts<V.Job.again(j, V.Tried.small(js, t)), V.Tried.small(js, t), s, ks, open>:
  match j t h:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _} Starts{hs, le, ep, hk, hst}:
      Starts{hs, le, ep, hk, hst}

def few_ends(few: Bool, +js: Names(), +j: V.Job, +t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>) -> After<ks, open, over, s, V.Tried.few(few, js, j, t)>:
  match few h:
    case True{} h:
      +t2 = V.Tried.small(js, t)
      ask_ends(V.Job.again(j, t2), t2, s, ks, open, over, small_starts(js, j, t, s, ks, open, h))
    case False{} Starts{+hs, +le, +ep, +hk, _}:
      ends(V.Job.heard(j, V.Tried.x(t)), j, t, s, ks, open, over, hs, le, ep, hk)

def job_ends(j: V.Job, +t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>) -> After<ks, open, over, s, V.Tried.run(j, t)>:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +js = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few_ends(V.Names.few(js, step, V.Part.ks(p)), js, V.Job{asked, p, old, step, choices, fit}, t, s, ks, open, over, h)

def run_ends(+j: V.Job, +t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, hs: {V.Job.serves(j, ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, le: Le(s, Job.step(j)), ep: {Job.part(j) == V.Names.part(Job.asked(j), V.Tried.x(t)) : V.Part},
  hk: {Y.Names.in(ks, V.Part.s(V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}, hst: {Bool.or(Bool.not(V.Job.stays(j)), V.Names.same(V.Job.asked(j), ks)) == True{} : Bool}) -> After<ks, open, over, s, V.Tried.run(j, t)>:
  job_ends(j, t, s, ks, open, over, Starts{hs, le, ep, hk, hst})

# The work of a page
# ------------------

def Part.held(+ks: Names(), x: Sh.Shelf) -> Data:
  {Y.Names.in(ks, V.Part.s(V.Names.part(ks, x))) == True{} : Bool}

def ran(+n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, st: V.Stay, a: After<ks, Sl.Instance.open(i), over, s, t>) ->
  After<ks, Sl.Instance.open(i), over, s, Worked.t(Go(n, Wo(t, i, names, over, q, ag), i, names, over, q, ag, st))>:
  match a:
    case After.done{+h}:
      %Equal.sym(V.Work, Wo(t, i, names, over, q, ag), V.Work.idle{t}, settled_idle(t, i, names, over, q, ag, ks, ea, h)) : After<ks, Sl.Instance.open(i), over, s, Worked.t(Go(n, _, i, names, over, q, ag, st))>
      %Equal.sym(V.Worked, Go(n, V.Work.idle{t}, i, names, over, q, ag, st), V.Worked{n, t}, go_idle(n, t, i, names, over, [q], ag, st)) : After<ks, Sl.Instance.open(i), over, s, Worked.t(_)>
      After.done{h}
    case After.more{h}:
      After.more{go_keep(n, Wo(t, i, names, over, q, ag), i, names, over, q, ag, st, 1n+s, ks, Sl.Instance.open(i), of_keep(t, i, names, over, q, ag, 1n+s, ks, Sl.Instance.open(i), h))}

# LEMMA (law change 1, open): the run in the core that stays settles the question, or leaves a failure at the step s.
# bs: the letters that the core that stays said of the asked defs; add the facts of the core that it needs
def kept_heard(h: V.Heard, +j: V.Job, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: Fs(), +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +bs: List<&2, Word(8n)>, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>,
  +eh: {V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}) == h : V.Heard}, hs: {V.Job.serves(j, ks, V.Names.part(ks, x), open) == True{} : Bool}, le: Le(s, Job.step(j)),
  hl: Kk.Len(V.Kept.book(V.Job.asked(j), x), bs), hf: Kk.Fits.All(V.Kept.book(V.Job.asked(j), x), 0n), hc: Kk.Cover(ks, V.Kept.book(V.Job.asked(j), x), V.Part.s(V.Job.old(j)), ps, os)) ->
  After<ks, open, over, s, V.Tried.kept.heard(h, j, V.Tried{w, x, ps, V.Ones.kept(V.Kept.book(V.Job.asked(j), x), bs, V.Part.s(V.Job.old(j)), os), fs, rs, g})>:
  match h:
    case V.Heard{Nil{}, sure}:
      +os2 = V.Ones.kept(V.Kept.book(V.Job.asked(j), x), bs, V.Part.s(V.Job.old(j)), os)
      After.done{settled_all(V.Known.all(ks, ps, os2), x, fs, ks, open, over,
        Kk.kept_known(ks, ps, V.Kept.book(V.Job.asked(j), x), bs, V.Part.s(V.Job.old(j)), os, hl, hf, Equal.cong(V.Heard, List<&2, V.Why>, y => Sp.Heard.why(y), V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}), V.Heard{Nil{}, sure}, eh), hc))}
    case V.Heard{Con{+y, +ys}, _}:
      After.more{ends_more(j, Con{y, ys}, False{}, fs, s, ks, V.Names.part(ks, x), open, hs, le)}

# a run of the core that stays settles the question, or leaves a failure at the step s. hl: a letter for each def of the run,
# hf: each index fits, hc: each name of the question is a def of the run that was not accepted before, or known already
def kept_ends(+bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried, +s: Nat, +ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, h: Starts<j, t, s, ks, open>,
  hl: Kk.Len(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs), hf: Kk.Fits.All(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), 0n),
  hc: Kk.Cover(ks, V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), V.Tried.parts(t), V.Tried.ones(t))) ->
  After<ks, open, over, s, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t)>:
  match t h:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} Starts{+hs, +le, _, _, _}:
      kept_heard(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}), j, w, x, ps, os, fs, rs, g, bs, s, ks, open, over, {==}, hs, le, hl, hf, hc)

# the run of j at the first unit, in the core that stays when it serves the run
def kept_after(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, h: Starts<j, t, s, ks, Sl.Instance.open(i)>) ->
  After<ks, Sl.Instance.open(i), over, s, Worked.t(Then(m, V.Tried.kept(r, j, t, at), i, names, over, q, ag))>:
  match r h:
    case (+bs, c) h:
      ran(m, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, q, ag, ks, ea, s, V.Stay.kept{c, at}, kept_ends(bs, j, t, s, ks, Sl.Instance.open(i), over, h))

def ran_after(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, h: Starts<j, t, s, ks, Sl.Instance.open(i)>) ->
  After<ks, Sl.Instance.open(i), over, s, Worked.t(Then(m, V.Job.ran(stays, j, t, st), i, names, over, q, ag))>:
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      kept_after(V.Kept.job(j, V.Tried.x(t), at, c), j, t, at, m, i, names, over, q, ag, ks, ea, s, h)
    case True{} V.Stay.none{}:
      ran(m, V.Tried.run(j, t), i, names, over, q, ag, ks, ea, s, V.Stay.none{}, job_ends(j, t, s, ks, Sl.Instance.open(i), over, h))
    case False{} st:
      ran(m, V.Tried.run(j, t), i, names, over, q, ag, ks, ea, s, st, job_ends(j, t, s, ks, Sl.Instance.open(i), over, h))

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

def run_paid(+n: Nat, r: V.Run, +t: V.Tried, +t2: V.Tried, +et: {V.Tried.x(t2) == V.Tried.x(t) : Sh.Shelf}, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, +step: Nat, +le: Le(s, step),
  hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)), fit: Fit(V.Tried.x(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i), step, r), st: V.Stay) ->
  After<ks, Sl.Instance.open(i), over, s, Worked.t(Go(n, V.Work.run{t2, r}, i, names, over, q, ag, st))>:
  match r fit:
    case V.Run{+j, +left} Sp.And{Sp.And{Sp.And{+ep, small}, cost}, +sv}:
      +x = V.Tried.x(t)
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +two = serves_job(j, left, step, ks, c, open, sv)
      +hl = E.And.l(Le(step, Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, two)
      +hs = E.And.r(Le(step, Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, two)
      +ex = Equal.sym(Sh.Shelf, V.Tried.x(t2), V.Tried.x(t), et)
      pay(n, left, j, t2, i, names, over, q, ag, st, w => After<ks, open, over, s, Worked.t(w)>, hn, big(left, small, cost),
        m => ran_after(V.Job.stays(j), j, t2, st, m, i, names, over, q, ag, ks, ea, s,
          Starts{
            (%ex : {V.Job.serves(j, ks, V.Names.part(ks, _), open) == True{} : Bool}; hs),
            K.le.trans(s, step, Job.step(j), le, hl),
            (%ex : {Job.part(j) == V.Names.part(Job.asked(j), _) : V.Part}; ep),
            (%ex : {Y.Names.in(ks, V.Part.s(V.Names.part(ks, _))) == True{} : Bool}; hk), serves_stays(j, left, step, ks, c, open, sv)}))

def began(+n: Nat, w: V.Work, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)),
  st: V.Stay, +r0: Nat, l0: Le(r0, s), b: Began<w, t, ks, Sl.Instance.open(i), s, Settled(ks, Sl.Instance.open(i), over, t)>) -> After<ks, Sl.Instance.open(i), over, r0, Worked.t(Go(n, w, i, names, over, q, ag, st))>:
  match b:
    case Began.idle{e, done}:
      %Equal.sym(V.Work, w, V.Work.idle{t}, e) : After<ks, Sl.Instance.open(i), over, r0, Worked.t(Go(n, _, i, names, over, q, ag, st))>
      %Equal.sym(V.Worked, Go(n, V.Work.idle{t}, i, names, over, q, ag, st), V.Worked{n, t}, go_idle(n, t, i, names, over, [q], ag, st)) : After<ks, Sl.Instance.open(i), over, r0, Worked.t(_)>
      After.done{done}
    case Began.run{+step, +runs, +r, e, +le, fit}:
      %Equal.sym(V.Work, w, V.Work.run{Runs(t, runs), r}, e) : After<ks, Sl.Instance.open(i), over, r0, Worked.t(Go(n, _, i, names, over, q, ag, st))>
      run_paid(n, r, t, Runs(t, runs), runs_x(t, runs), i, names, over, q, ag, ks, ea, r0, step, K.le.trans(r0, s, step, l0, le), hn, big, hk, fit, st)

def All(n: Nat, t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, fits: Bool, st: V.Stay) -> V.Tried:
  Worked.t(Pair.fst(V.Worked, V.Stay, V.Work.all(n, t, i, names, over, [q], ag, fits, st)))

def work(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Asks(q, names, ks), hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)), hs: Rests(t), +fits: Bool, st: V.Stay, +r0: Nat, l0: Le(r0, Step(ks, Sl.Instance.open(i), t))) ->
  After<ks, Sl.Instance.open(i), over, r0, All(n, t, i, names, over, q, True{}, fits, st)>:
  match n:
    case 0n:
      K.ff(After<ks, Sl.Instance.open(i), over, r0, All(0n, t, i, names, over, q, True{}, fits, st)>, hn)
    case 1n++m:
      began(1n+m, Wo(t, i, names, over, q, True{}), t, i, names, over, q, True{}, ks, ea, Step(ks, Sl.Instance.open(i), t), hn, big, hk, V.Stay.or(fits, st, V.Tried.x(t)), r0, l0, begins(t, i, names, over, q, ks, ea, hs))

def all_idle(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), -fits: Bool, -st: V.Stay, +h: Settled(ks, Sl.Instance.open(i), over, t)) -> Settled(ks, Sl.Instance.open(i), over, All(n, t, i, names, over, q, ag, fits, st)):
  match n:
    case 0n:
      h
    case 1n++m:
      %Equal.sym(V.Work, Wo(t, i, names, over, q, ag), V.Work.idle{t}, settled_idle(t, i, names, over, q, ag, ks, ea, h)) : Settled(ks, Sl.Instance.open(i), over, Worked.t(Go(1n+m, _, i, names, over, q, ag, V.Stay.or(fits, st, V.Tried.x(t)))))
      h

# How far the question is: settled, or it has a failure with the step s - 1
# -------------------------------------------------------------------------

type Stage<-ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, -t: V.Tried> is Data:
  Stage.done{h: Settled(ks, open, over, t)}
  Stage.at{h: Kept(s, ks, open, t)}

def later(+ks: Names(), +open: Names(), -over: Nm.Trie<Bool>, +s: Nat, +s0: Nat, +t2: V.Tried, le: Le(s, s0), a: After<ks, open, over, s0, t2>) -> Stage<ks, open, over, 1n+s, t2>:
  match a:
    case After.done{h}:
      Stage.done{h}
    case After.more{h}:
      Stage.at{K.le.trans(1n+s, 1n+s0, Step(ks, open, t2), le, h)}

# one page takes it one step further
# a page after a stage that was not settled
def stage_of(-ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, -t2: V.Tried, a: After<ks, open, over, s, t2>) -> Stage<ks, open, over, 1n+s, t2>:
  match a:
    case After.done{h}:
      Stage.done{h}
    case After.more{h}:
      Stage.at{h}

def stage(+n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Asks(q, names, ks), hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)), hs: Rests(t), +s: Nat, +fits: Bool, st: V.Stay,
  g: Stage<ks, Sl.Instance.open(i), over, s, t>) -> Stage<ks, Sl.Instance.open(i), over, 1n+s, All(n, t, i, names, over, q, True{}, fits, st)>:
  match g:
    case Stage.done{+h}:
      Stage.done{all_idle(n, t, i, names, over, q, True{}, ks, ea, fits, st, h)}
    case Stage.at{h}:
      stage_of(ks, Sl.Instance.open(i), over, s, All(n, t, i, names, over, q, True{}, fits, st), work(n, t, i, names, over, q, ks, ea, hn, big, hk, hs, fits, st, s, h))

# The work, with the core that stays, for any use of it
# -----------------------------------------------------
#
# The core that stays is linear, so a lemma of the work that sits next to another one gives the work y itself to its
# use R, with what it says of the last state of y (P). These are the lemmas above, in that form

def By(-P: V.Tried -> Data, e: V.Worked & V.Stay) -> Type:
  @-R: (V.Worked & V.Stay -> Type) -> (@y: V.Worked & V.Stay -> P(Worked.t(Pair.fst(V.Worked, V.Stay, y))) -> R(y)) -> R(e)

def Go.paid(m: Nat, r: V.Work & V.Stay, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool) -> V.Worked & V.Stay:
  V.Work.paid(r, w => st => V.Work.go(m, w, i, names, over, [q], ag, st))

def kept_keep_by(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t),
  ih: @w: V.Work -> @st: V.Stay -> @h: Works(k, ks, open, w) -> By(x => Kept(k, ks, open, x), V.Work.go(m, w, i, names, over, [q], ag, st))) ->
  By(x => Kept(k, ks, open, x), Go.paid(m, V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, [q], ag), i, names, over, q, ag)):
  match r:
    case (+bs, c):
      ih(Wo(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, q, ag), V.Stay.kept{c, at}, of_keep(V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, q, ag, k, ks, open, kept_of_keep(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t, k, ks, open, h)))

def ran_keep_by(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t),
  ih: @w: V.Work -> @st: V.Stay -> @h: Works(k, ks, open, w) -> By(x => Kept(k, ks, open, x), V.Work.go(m, w, i, names, over, [q], ag, st))) ->
  By(x => Kept(k, ks, open, x), Go.paid(m, V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, [q], ag), i, names, over, q, ag)):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      kept_keep_by(V.Kept.job(j, V.Tried.x(t), at, c), j, t, at, m, i, names, over, q, ag, k, ks, open, h, ih)
    case True{} V.Stay.none{}:
      ih(Wo(V.Tried.run(j, t), i, names, over, q, ag), V.Stay.none{}, of_keep(V.Tried.run(j, t), i, names, over, q, ag, k, ks, open, run_keep(j, t, k, ks, open, h)))
    case False{} st:
      ih(Wo(V.Tried.run(j, t), i, names, over, q, ag), st, of_keep(V.Tried.run(j, t), i, names, over, q, ag, k, ks, open, run_keep(j, t, k, ks, open, h)))

def pay_keep_by(r: V.Run, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +k: Nat, +ks: Names(), +open: Names(), h: Kept(k, ks, open, t),
  ih: @w: V.Work -> @st: V.Stay -> @h: Works(k, ks, open, w) -> By(x => Kept(k, ks, open, x), V.Work.go(m, w, i, names, over, [q], ag, st))) ->
  By(x => Kept(k, ks, open, x), Go.paid(m, V.Work.pay(r, t, i, names, over, [q], ag, st), i, names, over, q, ag)):
  match r:
    case V.Run{+j, 0n}:
      ran_keep_by(V.Job.stays(j), j, t, st, m, i, names, over, q, ag, k, ks, open, h, ih)
    case V.Run{+j, 1n}:
      ran_keep_by(V.Job.stays(j), j, t, st, m, i, names, over, q, ag, k, ks, open, h, ih)
    case V.Run{+j, 1n+(1n+(+l))}:
      ih(V.Work.run{t, V.Run{j, 1n+l}}, st, h)

def go_keep_by(+n: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, st: V.Stay, +k: Nat, +ks: Names(), +open: Names(), h: Works(k, ks, open, w)) ->
  By(x => Kept(k, ks, open, x), V.Work.go(n, w, i, names, over, [q], ag, st)):
  match n w:
    case n V.Work.idle{+t}:
      R => c => c((V.Worked{n, t}, st), h)
    case 0n V.Work.run{+t, +r}:
      R => c => c((V.Worked{0n, V.Tried.wait(t, r)}, st), wait_keep(t, r, k, ks, open, h))
    case 1n+m V.Work.run{+t, +r}:
      pay_keep_by(r, t, st, m, i, names, over, q, ag, k, ks, open, h, +w => st => h => go_keep_by(m, w, i, names, over, q, ag, st, k, ks, open, h))

# idle work stays idle, with the same core
def go_idle_by(n: Nat, -t: V.Tried, -i: D.Instance, -names: Nm.Trie<Bool>, -over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -again: Bool, -st: V.Stay) -> {V.Work.go(n, V.Work.idle{t}, i, names, over, qs, again, st) == (V.Worked{n, t}, st) : V.Worked & V.Stay}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def ran_by(+n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, st: V.Stay, a: After<ks, Sl.Instance.open(i), over, s, t>) ->
  By(x => After<ks, Sl.Instance.open(i), over, s, x>, V.Work.go(n, Wo(t, i, names, over, q, ag), i, names, over, [q], ag, st)):
  match a:
    case After.done{+h}:
      R => c => (%Equal.sym(V.Work, Wo(t, i, names, over, q, ag), V.Work.idle{t}, settled_idle(t, i, names, over, q, ag, ks, ea, h)) : R(V.Work.go(n, _, i, names, over, [q], ag, st))
        (%Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t}, i, names, over, [q], ag, st), (V.Worked{n, t}, st), go_idle_by(n, t, i, names, over, [q], ag, st)) : R(_)
          c((V.Worked{n, t}, st), After.done{h})))
    case After.more{h}:
      R => c => go_keep_by(n, Wo(t, i, names, over, q, ag), i, names, over, q, ag, st, 1n+s, ks, Sl.Instance.open(i), of_keep(t, i, names, over, q, ag, 1n+s, ks, Sl.Instance.open(i), h))(R, y => kh => c(y, After.more{kh}))

def kept_after_by(r: List<&2, Word(8n)> & Cr.Core, +j: V.Job, +t: V.Tried, +at: Nm.Trie<U32>, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, h: Starts<j, t, s, ks, Sl.Instance.open(i)>) ->
  By(x => After<ks, Sl.Instance.open(i), over, s, x>, Go.paid(m, V.Work.ran(V.Tried.kept(r, j, t, at), i, names, over, [q], ag), i, names, over, q, ag)):
  match r h:
    case (+bs, c) h:
      ran_by(m, V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t), i, names, over, q, ag, ks, ea, s, V.Stay.kept{c, at}, kept_ends(bs, j, t, s, ks, Sl.Instance.open(i), over, h))

def ran_after_by(stays: Bool, +j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, h: Starts<j, t, s, ks, Sl.Instance.open(i)>) ->
  By(x => After<ks, Sl.Instance.open(i), over, s, x>, Go.paid(m, V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, [q], ag), i, names, over, q, ag)):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      kept_after_by(V.Kept.job(j, V.Tried.x(t), at, c), j, t, at, m, i, names, over, q, ag, ks, ea, s, h)
    case True{} V.Stay.none{}:
      ran_by(m, V.Tried.run(j, t), i, names, over, q, ag, ks, ea, s, V.Stay.none{}, job_ends(j, t, s, ks, Sl.Instance.open(i), over, h))
    case False{} st:
      ran_by(m, V.Tried.run(j, t), i, names, over, q, ag, ks, ea, s, st, job_ends(j, t, s, ks, Sl.Instance.open(i), over, h))

# as pay, for any use of the work and the core after it
def pay_by(n: Nat, left: Nat, +j: V.Job, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, -st: V.Stay, -R: V.Worked & V.Stay -> Type, hn: Le(1n, n), +hl: Le(left, n),
  k: @m: Nat -> R(Go.paid(m, V.Work.ran(V.Tried.go(j, t, st), i, names, over, [q], ag), i, names, over, q, ag))) -> R(V.Work.go(n, V.Work.run{t, V.Run{j, left}}, i, names, over, [q], ag, st)):
  match n left:
    case 0n _:
      K.ff(R(V.Work.go(0n, V.Work.run{t, V.Run{j, left}}, i, names, over, [q], ag, st)), hn)
    case 1n+m 0n:
      k(m)
    case 1n+m 1n:
      k(m)
    case 1n++m 1n+(1n++l):
      pay_by(m, 1n+l, j, t, i, names, over, q, ag, st, R, K.le.trans(1n, 1n+l, m, K.le.of_zero(l), hl), hl, k)

def run_paid_by(+n: Nat, r: V.Run, +t: V.Tried, +t2: V.Tried, +et: {V.Tried.x(t2) == V.Tried.x(t) : Sh.Shelf}, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, +step: Nat, +le: Le(s, step),
  hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)), fit: Fit(V.Tried.x(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i), step, r), st: V.Stay) ->
  By(x => After<ks, Sl.Instance.open(i), over, s, x>, V.Work.go(n, V.Work.run{t2, r}, i, names, over, [q], ag, st)):
  match r fit:
    case V.Run{+j, +left} Sp.And{Sp.And{Sp.And{+ep, small}, cost}, +sv}:
      +x = V.Tried.x(t)
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +two = serves_job(j, left, step, ks, c, open, sv)
      +hl = E.And.l(Le(step, Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, two)
      +hs = E.And.r(Le(step, Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, two)
      +ex = Equal.sym(Sh.Shelf, V.Tried.x(t2), V.Tried.x(t), et)
      R => k => pay_by(n, left, j, t2, i, names, over, q, ag, st, R, hn, big(left, small, cost),
        m => ran_after_by(V.Job.stays(j), j, t2, st, m, i, names, over, q, ag, ks, ea, s,
          Starts{
            (%ex : {V.Job.serves(j, ks, V.Names.part(ks, _), open) == True{} : Bool}; hs),
            K.le.trans(s, step, Job.step(j), le, hl),
            (%ex : {Job.part(j) == V.Names.part(Job.asked(j), _) : V.Part}; ep),
            (%ex : {Y.Names.in(ks, V.Part.s(V.Names.part(ks, _))) == True{} : Bool}; hk), serves_stays(j, left, step, ks, c, open, sv)})(R, k))

def began_by(+n: Nat, w: V.Work, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ag: Bool, +ks: Names(), +ea: Asks(q, names, ks), +s: Nat, hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)),
  st: V.Stay, +r0: Nat, l0: Le(r0, s), b: Began<w, t, ks, Sl.Instance.open(i), s, Settled(ks, Sl.Instance.open(i), over, t)>) -> By(x => After<ks, Sl.Instance.open(i), over, r0, x>, V.Work.go(n, w, i, names, over, [q], ag, st)):
  match b:
    case Began.idle{e, done}:
      R => k => (%Equal.sym(V.Work, w, V.Work.idle{t}, e) : R(V.Work.go(n, _, i, names, over, [q], ag, st))
        (%Equal.sym(V.Worked & V.Stay, V.Work.go(n, V.Work.idle{t}, i, names, over, [q], ag, st), (V.Worked{n, t}, st), go_idle_by(n, t, i, names, over, [q], ag, st)) : R(_)
          k((V.Worked{n, t}, st), After.done{done})))
    case Began.run{+step, +runs, +r, e, +le, fit}:
      R => k => (%Equal.sym(V.Work, w, V.Work.run{Runs(t, runs), r}, e) : R(V.Work.go(n, _, i, names, over, [q], ag, st))
        run_paid_by(n, r, t, Runs(t, runs), runs_x(t, runs), i, names, over, q, ag, ks, ea, r0, step, K.le.trans(r0, s, step, l0, le), hn, big, hk, fit, st)(R, k))

def work_by(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Asks(q, names, ks), hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)), hs: Rests(t), +fits: Bool, st: V.Stay, +r0: Nat, l0: Le(r0, Step(ks, Sl.Instance.open(i), t))) ->
  By(x => After<ks, Sl.Instance.open(i), over, r0, x>, V.Work.all(n, t, i, names, over, [q], True{}, fits, st)):
  match n:
    case 0n:
      K.ff(By(x => After<ks, Sl.Instance.open(i), over, r0, x>, V.Work.all(0n, t, i, names, over, [q], True{}, fits, st)), hn)
    case 1n++m:
      began_by(1n+m, Wo(t, i, names, over, q, True{}), t, i, names, over, q, True{}, ks, ea, Step(ks, Sl.Instance.open(i), t), hn, big, hk, V.Stay.or(fits, st, V.Tried.x(t)), r0, l0, begins(t, i, names, over, q, ks, ea, hs))

# as stage: k gets the work with the stage that it comes to
def stage_by(+n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Asks(q, names, ks), hn: Le(1n, n), big: Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Part.held(ks, V.Tried.x(t)), hs: Rests(t), +s: Nat, +fits: Bool, st: V.Stay,
  g: Stage<ks, Sl.Instance.open(i), over, s, t>) -> By(x => Stage<ks, Sl.Instance.open(i), over, 1n+s, x>, V.Work.all(n, t, i, names, over, [q], True{}, fits, st)):
  match n g:
    case 0n Stage.done{+h}:
      R => k => k((V.Worked{0n, t}, st), Stage.done{h})
    case 1n++m Stage.done{+h}:
      R => k => (%Equal.sym(V.Work, Wo(t, i, names, over, q, True{}), V.Work.idle{t}, settled_idle(t, i, names, over, q, True{}, ks, ea, h)) : R(V.Work.go(1n+m, _, i, names, over, [q], True{}, V.Stay.or(fits, st, V.Tried.x(t))))
        k((V.Worked{1n+m, t}, V.Stay.or(fits, st, V.Tried.x(t))), Stage.done{h}))
    case n Stage.at{h}:
      R => k => work_by(n, t, i, names, over, q, ks, ea, hn, big, hk, hs, fits, st, s, h)(R, y => a => k(y, stage_of(ks, Sl.Instance.open(i), over, s, Worked.t(Pair.fst(V.Worked, V.Stay, y)), a)))
