import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../ones.bend as Oo
import ../small.bend as Q
import ./ones_kept.bend as Ok2
import ./ones_known.bend as Ok
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_last.bend as Lt
import ./solver_once.bend as O
import ./solver_say.bend as Sa
import ./solver_work.bend as W

# All work adds to what is known
# ==============================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Parts() -> Data:
  List<&2, V.Part>

def Fails() -> Data:
  List<&2, V.Failed>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# Parts
# -----

def Marked(ps: Parts()) -> Data:
  Sp.Every(V.Part, ps, p => Sp.Part.Marked(p))

def in_if(b: Bool, +j: Name(), +k: Name(), +s: Nm.Trie<Bool>, -r: Bool, e: {Sd.Name.is_eq(j, k) == b : Bool}, hj: Is(Y.Marks.has(j, s)), h: Is(Bool.or(b, r)), go: Is(r) -> Is(Y.Marks.has(k, s))) -> Is(Y.Marks.has(k, s)):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Is(Y.Marks.has(_, s))
      hj
    case False{}:
      go(h)

# a name of a list whose names all are in the set
def in_has(ks: Names(), +s: Nm.Trie<Bool>, +k: Name(), +hi: Is(Y.Names.in(ks, s)), h: Is(Th.Names.has(ks, k))) -> Is(Y.Marks.has(k, s)):
  match ks:
    case Nil{}:
      K.ff(Is(Y.Marks.has(k, s)), h)
    case Con{+j, +rest}:
      in_if(Sd.Name.is_eq(j, k), j, k, s, Th.Names.has(rest, k), {==}, Ck.and_then_l(Y.Marks.has(j, s), u => Y.Names.in(rest, s), hi), h, x => in_has(rest, s, k, Ck.and_then_r(Y.Marks.has(j, s), u => Y.Names.in(rest, s), hi), x))

# a part that has nothing more than p
def less_has(x: V.Part, p: V.Part, +k: Name(), m: Sp.Part.Marked(x), hl: Is(V.Part.is_less(x, p)), h: Is(V.Part.has(x, k))) -> Is(V.Part.has(p, k)):
  match x p m:
    case V.Part{+ks, +s} V.Part{js, +r} m:
      in_has(ks, r, k, hl, Equal.trans(Bool, Th.Names.has(ks, k), Y.Marks.has(k, V.Marks.of(ks)), True{}, Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Ck.marks(ks, k)), (%m : Is(Y.Marks.has(k, _)); h)))

def swap(a: Bool, b: Bool, c: Bool, h: Is(Bool.or(a, c))) -> Is(Bool.or(a, Bool.or(b, c))):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def out_if(less: Bool, b: Bool, +x: V.Part, +p: V.Part, +k: Name(), +rest: Parts(), -r: Bool, el: {V.Part.is_less(x, p) == less : Bool}, eb: {V.Part.has(x, k) == b : Bool}, m: Sp.Part.Marked(x), h: Is(Bool.or(b, r)), go: Is(r) -> Is(Bool.or(V.Part.has(p, k), V.Parts.has(rest, k)))) ->
  Is(Bool.or(V.Part.has(p, k), V.Parts.has(V.Parts.out.if(less, x, rest), k))):
  match less b:
    case True{} True{}:
      Lt.or_left(V.Part.has(p, k), V.Parts.has(rest, k), less_has(x, p, k, m, el, eb))
    case True{} False{}:
      go(h)
    case False{} True{}:
      Lt.or_right(V.Part.has(p, k), Bool.or(V.Part.has(x, k), V.Parts.has(rest, k)), Lt.or_left(V.Part.has(x, k), V.Parts.has(rest, k), eb))
    case False{} False{}:
      swap(V.Part.has(p, k), V.Part.has(x, k), V.Parts.has(rest, k), go(h))

def out_has(ps: Parts(), +p: V.Part, +k: Name(), m: Marked(ps), h: Is(V.Parts.has(ps, k))) -> Is(Bool.or(V.Part.has(p, k), V.Parts.has(V.Parts.out(ps, p), k))):
  match ps m:
    case Nil{} _:
      Lt.or_right(V.Part.has(p, k), False{}, h)
    case Con{+x, +rest} Sp.And{mx, mr}:
      out_if(V.Part.is_less(x, p), V.Part.has(x, k), x, p, k, V.Parts.out(rest, p), V.Parts.has(rest, k), {==}, {==}, mx, h, y => out_has(rest, p, k, mr, y))

def both_in(a: Bool, -b: Bool, -c: Bool, -d: Bool, h: Is(Bool.and(a, b)), l: Is(a) -> Is(c), r: Is(b) -> Is(d)) -> Is(Bool.and(c, d)):
  match a:
    case True{}:
      %Equal.sym(Bool, c, True{}, l({==})) : Is(Bool.and(_, d))
      r(h)
    case False{}:
      K.ff(Is(Bool.and(c, d)), h)

def add_all(ks: Names(), +p: V.Part, +ps: Parts(), +m: Marked(ps), h: Is(V.Parts.all(ks, ps))) -> Is(V.Parts.all(ks, V.Parts.add(p, ps))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      both_in(V.Parts.has(ps, k), V.Parts.all(rest, ps), V.Parts.has(V.Parts.add(p, ps), k), V.Parts.all(rest, V.Parts.add(p, ps)), h, x => out_has(ps, p, k, m, x), x => add_all(rest, p, ps, m, x))

def put_all(b: Bool, +ks: Names(), +p: V.Part, +ps: Parts(), m: Marked(ps), h: Is(V.Parts.all(ks, ps))) -> Is(V.Parts.all(ks, V.Parts.put(b, p, ps))):
  match b:
    case True{}:
      add_all(ks, p, ps, m, h)
    case False{}:
      h

def fine_all(js: Names(), +ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +ps: Parts(), m: Marked(ps), h: Is(V.Parts.all(ks, ps))) -> Is(V.Parts.all(ks, V.Parts.fine(js, sure, why, x, ps))):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      put_all(Bool.and(sure, Bool.and(Bool.not(V.Whys.meet(why, V.Marks.of(Con{k, rest}))), Y.Index.is_closed(Sh.Shelf.x(x), Con{k, rest}, V.Marks.of(Con{k, rest})))), ks, V.Part.of(Con{k, rest}), ps, m, h)

# What the runs told
# ------------------

def clear_more(fs: Fails(), +f: V.Failed, +ks: Names(), +c: V.Part, h: Is(V.Fails.clear(fs, ks, c))) -> Is(V.Fails.clear(V.Fails.add(fs, f), ks, c)):
  match fs:
    case Nil{}:
      K.ff(Is(V.Fails.clear([f], ks, c)), h)
    case Con{+x, +rest}:
      O.or_in(V.Failed.clears(x, ks, c), V.Fails.clear(rest, ks, c), V.Failed.clears(x, ks, c), V.Fails.clear(V.Fails.add(rest, f), ks, c), h, y => y, y => clear_more(rest, f, ks, c, y))

def said_more(fs: Fails(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), h: Is(Lt.Last(V.Fails.said(fs, ks, c, open)))) -> Is(Lt.Last(V.Fails.said(V.Fails.add(fs, f), ks, c, open))):
  match fs:
    case Nil{}:
      K.ff(Is(Lt.Last(V.Fails.said([f], ks, c, open))), h)
    case Con{+x, +rest}:
      O.last_both(V.Failed.hints(x, ks, c, open), V.Fails.said(rest, ks, c, open), V.Failed.hints(x, ks, c, open), V.Fails.said(V.Fails.add(rest, f), ks, c, open), h, y => y, y => said_more(rest, f, ks, c, open, y))

def hints_more(+fs: Fails(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), h: Is(Lt.Last(V.Fails.hints(fs, ks, c, open)))) -> Is(Lt.Last(V.Fails.hints(V.Fails.add(fs, f), ks, c, open))):
  O.once(V.Fails.said(V.Fails.add(fs, f), ks, c, open), Nm.Trie.empty{}, +k => Ck.marks_empty(Con{V.Lasts.byte(True{}), k}), said_more(fs, f, ks, c, open, O.back(V.Fails.said(fs, ks, c, open), Nm.Trie.empty{}, h)))

# the world and the shelf are the same, and what is known of the names stays
type Grows<-t: V.Tried, -u: V.Tried> is Type:
  Grows{
    ew: {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>}, ex: {V.Tried.x(u) == V.Tried.x(t) : Sh.Shelf},
    ps: @ks: Names() -> Is(V.Parts.all(ks, V.Tried.parts(t))) -> Is(V.Parts.all(ks, V.Tried.parts(u))),
    cl: @ks: Names() -> @c: V.Part -> Is(V.Fails.clear(V.Tried.fails(t), ks, c)) -> Is(V.Fails.clear(V.Tried.fails(u), ks, c)),
    hs: @ks: Names() -> @c: V.Part -> @open: Names() -> Is(Lt.Last(V.Fails.hints(V.Tried.fails(t), ks, c, open))) -> Is(Lt.Last(V.Fails.hints(V.Tried.fails(u), ks, c, open))),
    kn: @ks: Names() -> Is(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t))) -> Is(V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u)))}

def same(-t: V.Tried) -> Grows<t, t>:
  Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}

def then(-t: V.Tried, -u: V.Tried, -v: V.Tried, a: Grows<t, u>, b: Grows<u, v>) -> Grows<t, v>:
  match a b:
    case Grows{w, x, p, c, h, kp} Grows{w2, x2, p2, c2, h2, kp2}:
      Grows{
        Equal.trans(List<&2, Bk.Term>, V.Tried.world(v), V.Tried.world(u), V.Tried.world(t), w2, w), Equal.trans(Sh.Shelf, V.Tried.x(v), V.Tried.x(u), V.Tried.x(t), x2, x),
        +ks => y => p2(ks, p(ks, y)), +ks => +q => y => c2(ks, q, c(ks, q, y)), +ks => +q => +open => y => h2(ks, q, open, h(ks, q, open, y)), +k => y => kp2(k, kp(k, y))}

def marks(ps: Parts(), -i: D.Instance, -world: List<&2, Bk.Term>, h: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, world, p))) -> Marked(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{p, rest} Sp.And{Sp.And{m, _}, r}:
      Sp.And{m, marks(rest, i, world, r)}

def Tried.marked(-i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Marked(V.Tried.parts(t)):
  match t h:
    case V.Tried{world, x, parts, ones, fails, runs, glances} Sp.Tried.Of{_, _, ps, _, _, _, _}:
      marks(parts, i, world, ps)

def heard(y: V.Heard, +j: V.Job, t: V.Tried, +m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.heard(y, j, t)>:
  match y t:
    case V.Heard{Nil{}, True{}} V.Tried{world, x, +parts, +ones, fails, runs, glances}:
      Grows{{==}, {==}, +ks => h => add_all(ks, V.Job.p(j), parts, m, h), ks => c => h => h, ks => c => open => h => h,
        +ks => +h => Ok2.known_grow(ks, parts, V.Parts.add(V.Job.p(j), parts), ones, +qs => g => add_all(qs, V.Job.p(j), parts, m, g), h)}
    case V.Heard{Nil{}, False{}} V.Tried{world, +x, +parts, +ones, +fails, runs, glances}:
      Grows{
        {==}, {==}, +ks => h => fine_all(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{}), ks, False{}, Nil{}, x, parts, m, h),
        +ks => +c => h => clear_more(fails, V.Failed{j, Nil{}, False{}}, ks, c, h), +ks => +c => +open => h => hints_more(fails, V.Failed{j, Nil{}, False{}}, ks, c, open, h),
        +ks => +h => Ok2.known_grow(ks, parts, V.Parts.fine(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{}), False{}, Nil{}, x, parts), ones, +qs => g => fine_all(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{}), qs, False{}, Nil{}, x, parts, m, g), h)}
    case V.Heard{Con{+w, +why}, +sure} V.Tried{world, +x, +parts, +ones, +fails, runs, glances}:
      +all : List<&2, V.Why> = Con{w, why}
      Grows{
        {==}, {==}, +ks => h => fine_all(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), V.Whys.marks(all)), ks, sure, all, x, parts, m, h),
        +ks => +c => h => clear_more(fails, V.Failed{j, all, sure}, ks, c, h), +ks => +c => +open => h => hints_more(fails, V.Failed{j, all, sure}, ks, c, open, h),
        +ks => +h => Ok2.known_grow(ks, parts, V.Parts.fine(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), V.Whys.marks(all)), sure, all, x, parts), ones, +qs => g => fine_all(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), V.Whys.marks(all)), qs, sure, all, x, parts, m, g), h)}

# One unit after the other
# ------------------------

def Work.t(w: V.Work) -> V.Tried:
  match w:
    case V.Work.idle{t}:
      t
    case V.Work.run{t, _}:
      t

def taken(y: V.Taken, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: Parts(), -ones: Nm.Trie<Oo.One>, -fails: Fails(), -runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>) -> Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.taken(y, world, x, parts, ones, fails, glances))>:
  match y:
    case V.Taken{r, more}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}

def want(ws: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: Parts(), +ones: Nm.Trie<Oo.One>, -fails: Fails(), +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>) ->
  Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances))>:
  match ws:
    case Nil{}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}
    case Con{V.Want{+ks, +step}, +rest}:
      +all : List<&2, V.Want> = Con{V.Want{ks, step}, rest}
      +n = Nat.max(step, V.Wants.step(rest))
      taken(V.Runs.best(runs, n, V.Job.pick(V.Job.of(V.Wants.names(all), n, i, x, parts, ones), u => V.Wants.plain(all, over), ks, n, i, x, parts, ones), Sl.Instance.open(i)), world, x, parts, ones, fails, runs, glances)

def first_if(first: Bool, ws: List<&2, V.Want>, more: Unit -> List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: Parts(), +ones: Nm.Trie<Oo.One>, -fails: Fails(), +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>) ->
  Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.then(first, ws, more, i, over, world, x, parts, ones, fails, runs, glances))>:
  match first:
    case True{}:
      want(ws, i, over, world, x, parts, ones, fails, runs, glances)
    case False{}:
      want(more(Unit{}), i, over, world, x, parts, ones, fails, runs, glances)

def work_of(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool) -> Grows<t, Work.t(V.Work.of(t, i, names, over, qs, again))>:
  match t:
    case V.Tried{world, +x, +parts, +ones, +fails, +runs, glances}:
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      first_if(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances)

def shown(+shown: List<&2, V.Shown>, t: V.Tried) -> Grows<t, V.Tried.shown(shown, t)>:
  match t:
    case V.Tried{world, x, +parts, +ones, fails, runs, glances}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, +ks => +h => Ok2.known_read(ks, parts, shown, ones, h)}

def told(y: V.Told, +j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.told(y, j, t)>:
  match y:
    case V.Told{+h, +more}:
      then(t, V.Tried.heard(h, j, t), V.Tried.shown(more, V.Tried.heard(h, j, t)), heard(h, j, t, m), shown(more, V.Tried.heard(h, j, t)))

def ask(+j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.ask(j, t)>:
  told(V.Job.told(j, V.Tried.x(t)), j, t, m)

def small(+ks: Names(), t: V.Tried) -> Grows<t, V.Tried.small(ks, t)>:
  match t:
    case V.Tried{world, +x, +parts, +ones, fails, runs, glances}:
      +ds = Q.Shelf.names(x, ks)
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h,
        +qs => +h => Ok2.known_part(qs, parts, ds, True{}, x, V.Ones.part(ds, False{}, x, ones), Ok2.known_part(qs, parts, ds, False{}, x, ones, h))}

def small_marked(-ks: Names(), t: V.Tried, m: Marked(V.Tried.parts(t))) -> Marked(V.Tried.parts(V.Tried.small(ks, t))):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      m

def few(few: Bool, +ks: Names(), +j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.few(few, ks, j, t)>:
  match few:
    case True{}:
      +u = V.Tried.small(ks, t)
      then(t, V.Tried.small(ks, t), V.Tried.ask(V.Job.again(j, u), u), small(ks, t), ask(V.Job.again(j, u), u, small_marked(ks, t, m)))
    case False{}:
      heard(V.Job.heard(j, V.Tried.x(t)), j, t, m)

def run(j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.run(j, t)>:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few(V.Names.few(ks, step, V.Part.ks(p)), ks, V.Job{asked, p, old, step, choices, fit}, t, m)

def ran(+j: V.Job, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, m: Marked(V.Tried.parts(t))) -> Grows<t, Work.t(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again))>:
  then(t, V.Tried.run(j, t), Work.t(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), run(j, t, m), work_of(V.Tried.run(j, t), i, names, over, qs, again))

def Worked.t(x: V.Worked) -> V.Tried:
  match x:
    case V.Worked{_, t}:
      t

def wait(t: V.Tried, -r: V.Run) -> Grows<t, V.Tried.wait(t, r)>:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}

# A look at a question
# --------------------

def Of(+fs: Fails(), +x: Sh.Shelf, +ks: Names()) -> Bool:
  V.Fails.clear(fs, ks, V.Names.part(ks, x))

# all that is told of the names, but for the fuel
def Told(+fs: Fails(), +x: Sh.Shelf, +i: D.Instance, +ks: Names()) -> Hints():
  V.Names.hints(ks, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), fs, V.Names.part(ks, x), Sl.Instance.open(i))

def Glance.clear(g: V.Glance) -> Bool:
  match g:
    case V.Glance{_, clear, _}:
      clear

def Glance.hints(g: V.Glance) -> Hints():
  match g:
    case V.Glance{_, _, hints}:
      hints

# what a look says
type View<-g: V.Glance, -c: Bool, -hs: Hints()> is Data:
  View{ec: {Glance.clear(g) == c : Bool}, el: {Lt.Last(Glance.hints(g)) == Bool.and(Bool.not(c), Lt.Last(hs)) : Bool}}

def view_if(c: Bool, -ks: Names(), -hs: Hints(), -told: Hints(), e: {Lt.Last(told) == Lt.Last(hs) : Bool}) -> View<V.Glance.if(c, ks, u => told), c, hs>:
  match c:
    case True{}:
      View{{==}, {==}}
    case False{}:
      View{{==}, e}

def last_limit(ds: List<&2, Bk.Def>, -open: Names()) -> {Lt.Last(V.Limit.hints(ds, open)) == False{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, _}:
      {==}

def last_fuel(told: Bool, hs: Hints(), +ds: List<&2, Bk.Def>, +open: Names(), -k: Name(), -n: U32) -> {Lt.Last(V.Fuel.if(told, hs, u => V.Limit.hints(ds, open), u => Sl.Hint.fuel{k, n})) == Lt.Last(hs) : Bool}:
  match told hs:
    case True{} Con{_, _}:
      {==}
    case True{} Nil{}:
      last_limit(ds, open)
    case False{} hs:
      {==}

def view_of(t: V.Tried, +i: D.Instance, +ks: Names()) -> View<V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks), Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)>:
  match t:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +bad = V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))
      view_if(Of(fs, x, ks), ks, Told(fs, x, i, ks), V.Tried.hints(V.Tried{world, x, ps, ones, fs, runs, gs}, open, Sp.Names.marked(i), bad, ks, c),
        last_fuel(V.Fails.told(fs, ks, c, open), Told(fs, x, i, ks), V.Part.book(c, x), open, V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c)))))))

def same_eq(a: Names(), b: Names(), +h: Is(V.Names.same(a, b))) -> {a == b : Names()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{k, +rest}:
      K.ff({Nil{} == Con{k, rest} : Names()}, h)
    case Con{j, +rest} Nil{}:
      K.ff({Con{j, rest} == Nil{} : Names()}, h)
    case Con{+j, +a} Con{+k, +b}:
      %Np.name.eq(j, k, K.and.l(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{_, b} : Names()}
      %same_eq(a, b, K.and.r(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{j, _} : Names()}
      {==}

def view_kept(+js: Names(), -clear: Bool, -hints: Hints(), -ks: Names(), +fs: Fails(), +x: Sh.Shelf, +i: D.Instance, es: {js == ks : Names()}, h: Sp.Glance.Ok(i, x, fs, V.Glance{js, clear, hints})) -> View<V.Glance{js, clear, hints}, Of(fs, x, ks), Told(fs, x, i, ks)>:
  match h:
    case Sp.And{_, eg}:
      %es : View<V.Glance{js, clear, hints}, Of(fs, x, _), Told(fs, x, i, _)>
      %Equal.sym(V.Glance, V.Glance{js, clear, hints}, V.Glance.of(V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), js), eg) : View<_, Of(fs, x, js), Told(fs, x, i, js)>
      view_of(V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}, i, js)

def view_pick(b: Bool, +js: Names(), -clear: Bool, -hints: Hints(), +ks: Names(), +fs: Fails(), +x: Sh.Shelf, +i: D.Instance, -new: Unit -> V.Glance, eb: {V.Names.same(js, ks) == b : Bool}, h: Sp.Glance.Ok(i, x, fs, V.Glance{js, clear, hints}), w: View<new(Unit{}), Of(fs, x, ks), Told(fs, x, i, ks)>) ->
  View<V.Glance.pick(b, V.Glance{js, clear, hints}, new), Of(fs, x, ks), Told(fs, x, i, ks)>:
  match b:
    case True{}:
      view_kept(js, clear, hints, ks, fs, x, i, same_eq(js, ks, eb), h)
    case False{}:
      w

def view_or(m: Maybe<&2, V.Glance>, +ks: Names(), +fs: Fails(), +x: Sh.Shelf, +i: D.Instance, -new: Unit -> V.Glance, h: Sp.Maybe.Every(V.Glance, m, g => Sp.Glance.Ok(i, x, fs, g)), w: View<new(Unit{}), Of(fs, x, ks), Told(fs, x, i, ks)>) ->
  View<V.Glance.or(m, ks, new), Of(fs, x, ks), Told(fs, x, i, ks)>:
  match m:
    case None{}:
      w
    case Some{V.Glance{+js, +clear, +hints}}:
      view_pick(V.Names.same(js, ks), js, clear, hints, ks, fs, x, i, new, {==}, h, w)

def Got(+t: V.Tried, +i: D.Instance, +ks: Names()) -> V.Glance:
  V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks)

# the look that is kept, and a new one
def view_get(t: V.Tried, +i: D.Instance, +ks: Names(), h: Sp.Tried.Ok(i, t)) -> View<Got(t, i, ks), Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)>:
  match t h:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, eg}:
      +t0 : V.Tried = V.Tried{world, x, ps, ones, fs, runs, gs}
      view_or(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), ks, fs, x, i, u => V.Glance.of(t0, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks),
        E.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), eg), view_of(t0, i, ks))

# What is said of a question
# --------------------------

def if_more(b: Bool, b2: Bool, -room: Bool, -room2: Bool, -w: List<&2, Bk.Term>, -w2: List<&2, Bk.Term>, -one: Unit -> V.Say, -two: Unit -> V.Say, i: Is(b) -> Is(b2), go: {b2 == False{} : Bool} -> Sa.More<one(Unit{}), two(Unit{})>) -> Sa.More<V.Say.if(b, room, w, one), V.Say.if(b2, room2, w2, two)>:
  match b b2:
    case _ True{}:
      Sa.More{h => {==}, h => {==}}
    case True{} False{}:
      K.ff(Sa.More<V.Say.if(True{}, room, w, one), V.Say.if(False{}, room2, w2, two)>, i({==}))
    case False{} False{}:
      go({==})

# the same worlds, and then something that says more
def rest_more(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, +room2: Bool, -one: Unit -> V.Say, -two: Unit -> V.Say, h: Sa.More<one(Unit{}), two(Unit{})>) -> Sa.More<V.Tried.say(ts, ks, room, one), V.Tried.say(ts, ks, room2, two)>:
  match ts:
    case Nil{}:
      h
    case Con{+t, +more}:
      if_more(V.Tried.has(t, ks), V.Tried.has(t, ks), room, room2, V.Tried.world(t), V.Tried.world(t), u => V.Tried.say(more, ks, room, one), u => V.Tried.say(more, ks, room2, two), y => y, e => rest_more(more, ks, room, room2, one, two, h))

def goals_more(ok: Bool, -i: D.Instance, -a: Hints(), -b: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(b)), y: Is(Lt.Last(V.Goals.put(ok, i, a)))) -> Is(Lt.Last(V.Goals.put(ok, i, b))):
  match ok:
    case True{}:
      {==}
    case False{}:
      h(y)

def best_more(b: V.Best, +a: Hints(), +c: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(c)), y: Is(Lt.Last(V.Best.put(b, a)))) -> Is(Lt.Last(V.Best.put(b, c))):
  match b:
    case V.Best{_, Some{+x}}:
      O.or_in(V.Hint.lasts(x), Lt.Last(a), V.Hint.lasts(x), Lt.Last(c), y, z => z, h)
    case V.Best{_, None{}}:
      h(y)

def turn_more(b: Bool, +hints: Hints(), +stay: V.Best, +split: V.Best, +a: Hints(), +c: Hints(), -next: Hints(), -next2: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(c)), go: (Is(Lt.Last(a)) -> Is(Lt.Last(c))) -> Is(Lt.Last(next)) -> Is(Lt.Last(next2)),
  y: Is(Lt.Last(V.Turn.hints.if(b, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, a))), u => next)))) -> Is(Lt.Last(V.Turn.hints.if(b, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, c))), u => next2))):
  match b:
    case True{}:
      best_more(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, a)), V.Best.put(split, List.append(&2, Sl.Hint, hints, c)),
        z => best_more(split, List.append(&2, Sl.Hint, hints, a), List.append(&2, Sl.Hint, hints, c), z => O.last_both(hints, a, hints, c, z, z => z, h), z), y)
    case False{}:
      go(h, y)

def turns_more(ts: List<&2, V.Turn>, +ks: Names(), +a: Hints(), +c: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(c)), y: Is(Lt.Last(V.Turns.hints(ts, ks, a)))) -> Is(Lt.Last(V.Turns.hints(ts, ks, c))):
  match ts:
    case Nil{}:
      h(y)
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      turn_more(V.Names.same(js, ks), hints, stay, split, a, c, V.Turns.hints(more, ks, a), V.Turns.hints(more, ks, c), h, h => y => turns_more(more, ks, a, c, h, y), y)

def twice_more(m: Maybe<&2, V.Misnamed>, -a: Hints(), -b: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(b)), y: Is(Lt.Last(V.Twice.put(m, a)))) -> Is(Lt.Last(V.Twice.put(m, b))):
  match m:
    case None{}:
      h(y)
    case Some{V.Misnamed{True{}, k}}:
      h(y)
    case Some{V.Misnamed{False{}, k}}:
      h(y)

def told_more(+fs: Fails(), +gs: Fails(), +x: Sh.Shelf, +i: D.Instance, +ks: Names(), h: Is(Lt.Last(V.Fails.hints(fs, ks, V.Names.part(ks, x), Sl.Instance.open(i)))) -> Is(Lt.Last(V.Fails.hints(gs, ks, V.Names.part(ks, x), Sl.Instance.open(i)))), y: Is(Lt.Last(Told(fs, x, i, ks)))) -> Is(Lt.Last(Told(gs, x, i, ks))):
  +c = V.Names.part(ks, x)
  +open = Sl.Instance.open(i)
  +names = Sp.Names.marked(i)
  +w = V.Hints.within(V.Hints.bad(Sl.Instance.book(i), names), V.Part.s(c))
  twice_more(V.Names.twice(ks, names), List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), w), List.append(&2, Sl.Hint, V.Fails.hints(gs, ks, c, open), w),
    z => O.last_both(V.Fails.hints(fs, ks, c, open), w, V.Fails.hints(gs, ks, c, open), w, z, h, z => z), y)

def is_eq(-a: Bool, -b: Bool, e: {a == b : Bool}, h: Is(a)) -> Is(b):
  Equal.trans(Bool, b, a, True{}, Equal.sym(Bool, a, b, e), h)

# what lasts of the first look lasts in the second one, when that one does not say that all is proven
def look_more(-g: V.Glance, -g2: V.Glance, +c: Bool, -c2: Bool, -a: Hints(), -b: Hints(), v: View<g, c, a>, v2: View<g2, c2, b>, e: {Glance.clear(g2) == False{} : Bool}, h: Is(Lt.Last(a)) -> Is(Lt.Last(b)), y: Is(Lt.Last(Glance.hints(g)))) -> Is(Lt.Last(Glance.hints(g2))):
  match v v2:
    case View{_, el} View{ec2, el2}:
      +e2 : {c2 == False{} : Bool} = Equal.trans(Bool, c2, Glance.clear(g2), False{}, Equal.sym(Bool, Glance.clear(g2), c2, ec2), e)
      is_eq(Lt.Last(b), Lt.Last(Glance.hints(g2)), Equal.sym(Bool, Lt.Last(Glance.hints(g2)), Lt.Last(b), (%e2 : {Lt.Last(Glance.hints(g2)) == Bool.and(Bool.not(_), Lt.Last(b)) : Bool}; el2)),
        h(K.and.r(Bool.not(c), Lt.Last(a), is_eq(Lt.Last(Glance.hints(g)), Bool.and(Bool.not(c), Lt.Last(a)), el, y))))

def clear_view(-g: V.Glance, -g2: V.Glance, -c: Bool, -c2: Bool, -a: Hints(), -b: Hints(), v: View<g, c, a>, v2: View<g2, c2, b>, h: Is(c) -> Is(c2), y: Is(Glance.clear(g))) -> Is(Glance.clear(g2)):
  match v v2:
    case View{ec, _} View{ec2, _}:
      is_eq(c2, Glance.clear(g2), Equal.sym(Bool, Glance.clear(g2), c2, ec2), h(is_eq(Glance.clear(g), c, ec, y)))

def Hs(+ok: Bool, +i: D.Instance, +turns: List<&2, V.Turn>, +ks: Names(), +g: V.Glance) -> Hints():
  V.Goals.put(ok, i, V.Turns.hints(turns, ks, Glance.hints(g)))

def Ok(+i: D.Instance, +whole: Bool, +ks: Names()) -> Bool:
  Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i))))

def goals_is(g: V.Glance, +i: D.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names()) ->
  {V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks) == V.Say.if(Glance.clear(g), room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{Hs(Ok(i, whole, ks), i, turns, ks, g)})) : V.Say}:
  match g:
    case V.Glance{+js, +clear, +hints}:
      {==}

def goals_say(+t: V.Tried, +u: V.Tried, +i: D.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +room2: Bool, +ks: Names(), +vt: View<Got(t, i, ks), Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)>,
  +vu: View<Got(u, i, ks), Of(V.Tried.fails(u), V.Tried.x(t), ks), Told(V.Tried.fails(u), V.Tried.x(t), i, ks)>, cl: Is(Of(V.Tried.fails(t), V.Tried.x(t), ks)) -> Is(Of(V.Tried.fails(u), V.Tried.x(t), ks)),
  hs: Is(Lt.Last(Told(V.Tried.fails(t), V.Tried.x(t), i, ks))) -> Is(Lt.Last(Told(V.Tried.fails(u), V.Tried.x(t), i, ks)))) ->
  Sa.More<V.Goals.say(Got(t, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), V.Goals.say(Got(u, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks)>:
  +g = Got(t, i, ks)
  +g2 = Got(u, i, ks)
  +ok = Ok(i, whole, ks)
  %Equal.sym(V.Say, V.Goals.say(g, i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), V.Say.if(Glance.clear(g), room, V.Tried.world(t), u => V.Tried.say(more, ks, room, v => V.Say.unknown{Hs(ok, i, turns, ks, g)})), goals_is(g, i, whole, V.Tried.world(t), more, turns, room, ks)) :
    Sa.More<_, V.Goals.say(g2, i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks)>
  %Equal.sym(V.Say, V.Goals.say(g2, i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks), V.Say.if(Glance.clear(g2), room2, V.Tried.world(u), u => V.Tried.say(more, ks, room2, v => V.Say.unknown{Hs(ok, i, turns, ks, g2)})), goals_is(g2, i, whole, V.Tried.world(u), more, turns, room2, ks)) :
    Sa.More<V.Say.if(Glance.clear(g), room, V.Tried.world(t), u => V.Tried.say(more, ks, room, v => V.Say.unknown{Hs(ok, i, turns, ks, g)})), _>
  if_more(Glance.clear(g), Glance.clear(g2), room, room2, V.Tried.world(t), V.Tried.world(u), u => V.Tried.say(more, ks, room, v => V.Say.unknown{Hs(ok, i, turns, ks, g)}), u => V.Tried.say(more, ks, room2, v => V.Say.unknown{Hs(ok, i, turns, ks, g2)}),
    y => clear_view(g, g2, Of(V.Tried.fails(t), V.Tried.x(t), ks), Of(V.Tried.fails(u), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks), Told(V.Tried.fails(u), V.Tried.x(t), i, ks), vt, vu, cl, y),
    e => rest_more(more, ks, room, room2, v => V.Say.unknown{Hs(ok, i, turns, ks, g)}, v => V.Say.unknown{Hs(ok, i, turns, ks, g2)}, Sa.More{
      y => K.ff(Is(False{}), y),
      y => goals_more(ok, i, V.Turns.hints(turns, ks, Glance.hints(g)), V.Turns.hints(turns, ks, Glance.hints(g2)),
        z => turns_more(turns, ks, Glance.hints(g), Glance.hints(g2), z => look_more(g, g2, Of(V.Tried.fails(t), V.Tried.x(t), ks), Of(V.Tried.fails(u), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks), Told(V.Tried.fails(u), V.Tried.x(t), i, ks), vt, vu, e, hs, z), z), y)}))

# LEMMA (law change 1, open): a name known in t is known in u, when u grew from t. ps: the parts grew. If Grows must
# keep the ones too, add the field to Grows and take it here
# a name known in t is known in u, when u grew from t
def known_more(-t: V.Tried, -u: V.Tried, +ks: Names(), kn: @ks: Names() -> Is(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t))) -> Is(V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u))),
  h: Is(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)))) -> Is(V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u))):
  kn(ks, h)

# what is said of a question when one world grew
def ask_more(a: V.Ask, +t: V.Tried, +u: V.Tried, +i: D.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +room2: Bool, ht: Sp.Tried.Ok(i, t), hu: Sp.Tried.Ok(i, u), g: Grows<t, u>) ->
  Sa.More<V.Ask.say(a, i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), whole, t, more, turns, room), V.Ask.say(a, i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), whole, u, more, turns, room2)>:
  match a g:
    case V.Ask.bad{+m} _:
      Sa.More{h => h, h => h}
    case V.Ask.open{+at, +tag} _:
      Sa.More{h => h, h => h}
    case V.Ask.goals{+ks} Grows{_, ex, ps, cl, hs, kp}:
      +c = V.Names.part(ks, V.Tried.x(t))
      if_more(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u)), room, room2, V.Tried.world(t), V.Tried.world(u), v => V.Goals.say(Got(t, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), v => V.Goals.say(Got(u, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks),
        y => known_more(t, u, ks, kp, y), e => goals_say(t, u, i, whole, more, turns, room, room2, ks, view_get(t, i, ks, ht),
          (%ex : View<Got(u, i, ks), Of(V.Tried.fails(u), _, ks), Told(V.Tried.fails(u), _, i, ks)>; view_get(u, i, ks, hu)),
          y => cl(ks, c, y), y => told_more(V.Tried.fails(t), V.Tried.fails(u), V.Tried.x(t), i, ks, z => hs(ks, c, Sl.Instance.open(i), z), y)))
