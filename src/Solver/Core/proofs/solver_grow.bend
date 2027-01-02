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
import ./solver_check.bend as Ck
import ./solver_every.bend as E
import ./solver_last.bend as Lt
import ./solver_once.bend as O
import ./solver_say.bend as Sa
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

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

# Parts
# -----

def Marked(ps: Parts()) -> Data:
  Sp.Every(V.Part, ps, p => Sp.Part.Marked(p))

# a name of a list whose names all are in the set
def in_has(ks: Names(), +s: Nm.Trie<Bool>, +k: Name(), +hi: K.Yes(Y.Names.in(ks, s)), h: K.Yes(Th.Names.has(ks, k))) -> K.Yes(Y.Marks.has(k, s)):
  match ks:
    case Nil{}:
      K.ff(K.Yes(Y.Marks.has(k, s)), h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K.Yes(Te.or.of2(b, rest, k)) -> K.Yes(Y.Marks.has(k, s)), e => h2 => (%Np.name.eq(j, k, e) : K.Yes(Y.Marks.has(_, s)); K.and.l(Y.Marks.has(j, s), Y.Names.in(rest, s), hi)), e => h2 => in_has(rest, s, k, K.and.r(Y.Marks.has(j, s), Y.Names.in(rest, s), hi), h2))(h)

def out_has(ps: Parts(), +p: V.Part, +k: Name(), m: Marked(ps), h: K.Yes(V.Parts.has(ps, k))) -> K.Yes(Bool.or(V.Part.has(p, k), V.Parts.has(V.Parts.out(ps, p), k))):
  match ps m:
    case Nil{} _:
      Bo.or.r(V.Part.has(p, k), False{}, h)
    case Con{+x, +rest} Sp.And{mx, mr}:
      +t3 = V.Part.has(p, k)
      +t2 = V.Part.has(x, k)
      -t1 = V.Parts.has(V.Parts.out(rest, p), k)
      {\{True: \{True: el2 => eb2 => h4 => Bo.or.l(t3, t1, {\{V.Part: +ks => _ => \{V.Part: _ => r2 => m2 => hl2 => h2 => in_has(ks, r2, k, hl2, (%Ck.marks(ks, k) : {_ == True{} : Bool}; (%m2 : K.Yes(Y.Marks.has(k, _)); h2))); \{}}; \{}} : @x2: V.Part -> @p2: V.Part -> @m3: Sp.Part.Marked(x2) -> @hl2: K.Yes(V.Part.is_less(x2, p2)) -> @h2: K.Yes(V.Part.has(x2, k)) -> K.Yes(V.Part.has(p2, k))}(x, p, mx, el2, eb2)); \{False: el2 => eb2 => h4 => out_has(rest, p, k, mr, h4); \{}}}; \{False: \{True: el2 => eb2 => h4 => Bo.or.r(t3, Bool.or(t2, t1), Bo.or.l(t2, t1, eb2)); \{False: el2 => eb2 => h4 => {\{True: _ => h3 => {==}; \{False: \{True: h3 => {==}; \{False: h3 => h3; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h3: K.Yes(Bool.or(a2, t1)) -> K.Yes(Bool.or(a2, Bool.or(b2, t1)))}(t3, t2, out_has(rest, p, k, mr, h4)); \{}}}; \{}}} : @less2: Bool -> @b3: Bool -> @el2: {V.Part.is_less(x, p) == less2 : Bool} -> @eb2: {t2 == b3 : Bool} -> @h4: K.Yes(Bool.or(b3, V.Parts.has(rest, k))) -> K.Yes(Bool.or(t3, V.Parts.has(V.Parts.out.if(less2, x, V.Parts.out(rest, p)), k)))}(V.Part.is_less(x, p), t2, {==}, {==}, h)

def add_all(ks: Names(), +p: V.Part, +ps: Parts(), +m: Marked(ps), h: K.Yes(V.Parts.all(ks, ps))) -> K.Yes(V.Parts.all(ks, V.Parts.add(p, ps))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      K.both_in(V.Parts.has(ps, k), V.Parts.all(rest, ps), V.Parts.has(V.Parts.add(p, ps), k), V.Parts.all(rest, V.Parts.add(p, ps)), h, x => out_has(ps, p, k, m, x), x => add_all(rest, p, ps, m, x))

def fine_all(+js: Names(), +ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +ps: Parts(), m: Marked(ps), +h: K.Yes(V.Parts.all(ks, ps))) -> K.Yes(V.Parts.all(ks, V.Parts.fine(js, sure, why, x, ps))):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      By.bool(Bool.and(sure, Bool.and(Bool.not(V.Whys.meet(why, V.Marks.of(js))), Y.Index.is_closed(Sh.Shelf.x(x), js, V.Marks.of(js)))), b => K.Yes(V.Parts.all(ks, V.Parts.put(b, V.Part.of(js), ps))), add_all(ks, V.Part.of(js), ps, m, h), h)

# What the runs told
# ------------------

def clear_more(fs: Fails(), +f: V.Failed, +ks: Names(), +c: V.Part, h: K.Yes(V.Fails.clear(fs, ks, c))) -> K.Yes(V.Fails.clear(V.Fails.add(fs, f), ks, c)):
  match fs:
    case Nil{}:
      K.ff(K.Yes(V.Fails.clear([f], ks, c)), h)
    case Con{+x, +rest}:
      Bo.or.map(V.Failed.clears(x, ks, c), V.Fails.clear(rest, ks, c), V.Failed.clears(x, ks, c), V.Fails.clear(V.Fails.add(rest, f), ks, c), h, y => y, y => clear_more(rest, f, ks, c, y))

def said_more(fs: Fails(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), h: K.Yes(Lt.Last(V.Fails.said(fs, ks, c, open)))) -> K.Yes(Lt.Last(V.Fails.said(V.Fails.add(fs, f), ks, c, open))):
  match fs:
    case Nil{}:
      K.ff(K.Yes(Lt.Last(V.Fails.said([f], ks, c, open))), h)
    case Con{+x, +rest}:
      O.last_both(V.Failed.hints(x, ks, c, open), V.Fails.said(rest, ks, c, open), V.Failed.hints(x, ks, c, open), V.Fails.said(V.Fails.add(rest, f), ks, c, open), h, y => y, y => said_more(rest, f, ks, c, open, y))

def hints_more(+fs: Fails(), +f: V.Failed, +ks: Names(), +c: V.Part, +open: Names(), h: K.Yes(Lt.Last(V.Fails.hints(fs, ks, c, open)))) -> K.Yes(Lt.Last(V.Fails.hints(V.Fails.add(fs, f), ks, c, open))):
  O.once(V.Fails.said(V.Fails.add(fs, f), ks, c, open), Nm.Trie.empty{}, k => Ck.marks_empty(Con{V.Lasts.byte(True{}), k}), said_more(fs, f, ks, c, open, O.back(V.Fails.said(fs, ks, c, open), Nm.Trie.empty{}, h)))

# the world and the shelf are the same, and what is known of the names stays
type Grows<-t: V.Tried, -u: V.Tried> is Type:
  Grows{
    ew: {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>}, ex: {V.Tried.x(u) == V.Tried.x(t) : Sh.Shelf},
    ps: @ks: Names() -> K.Yes(V.Parts.all(ks, V.Tried.parts(t))) -> K.Yes(V.Parts.all(ks, V.Tried.parts(u))),
    cl: @ks: Names() -> @c: V.Part -> K.Yes(V.Fails.clear(V.Tried.fails(t), ks, c)) -> K.Yes(V.Fails.clear(V.Tried.fails(u), ks, c)),
    hs: @ks: Names() -> @c: V.Part -> @open: Names() -> K.Yes(Lt.Last(V.Fails.hints(V.Tried.fails(t), ks, c, open))) -> K.Yes(Lt.Last(V.Fails.hints(V.Tried.fails(u), ks, c, open))),
    kn: @ks: Names() -> K.Yes(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t))) -> K.Yes(V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u)))}

def same(-t: V.Tried) -> Grows<t, t>:
  Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}

def then(-t: V.Tried, -u: V.Tried, -v: V.Tried, a: Grows<t, u>, b: Grows<u, v>) -> Grows<t, v>:
  match a b:
    case Grows{w, x, p, c, h, kp} Grows{w2, x2, p2, c2, h2, kp2}:
      Grows{
        Equal.trans(List<&2, Bk.Term>, V.Tried.world(v), V.Tried.world(u), V.Tried.world(t), w2, w), (%x : {V.Tried.x(v) == _ : Sh.Shelf}; x2),
        +ks => y => p2(ks, p(ks, y)), +ks => +q => y => c2(ks, q, c(ks, q, y)), +ks => +q => +open => y => h2(ks, q, open, h(ks, q, open, y)), +k => y => kp2(k, kp(k, y))}

def marks(ps: Parts(), -i: D.Instance, -world: List<&2, Bk.Term>, h: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, world, p))) -> Marked(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Sp.And{Sp.And{m, _}, r}:
      Sp.And{m, marks(rest, i, world, r)}

def Tried.marked(-i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Marked(V.Tried.parts(t)):
  match t h:
    case V.Tried{world, _, parts, _, _, _, _} Sp.Tried.Of{_, _, ps, _, _, _, _}:
      marks(parts, i, world, ps)

def heard(y: V.Heard, +j: V.Job, t: V.Tried, +m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.heard(y, j, t)>:
  match y t:
    case V.Heard{Nil{}, True{}} V.Tried{_, _, +parts, +ones, _, _, _}:
      Grows{{==}, {==}, +ks => h => add_all(ks, V.Job.p(j), parts, m, h), ks => c => h => h, ks => c => open => h => h,
        ks => h => Ok2.known_grow(ks, parts, V.Parts.add(V.Job.p(j), parts), ones, qs => g => add_all(qs, V.Job.p(j), parts, m, g), h)}
    case V.Heard{Nil{}, False{}} V.Tried{_, +x, +parts, +ones, +fails, _, _}:
      +t1 = Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{})
      Grows{
        {==}, {==}, +ks => h => fine_all(t1, ks, False{}, Nil{}, x, parts, m, h),
        +ks => +c => h => clear_more(fails, V.Failed{j, Nil{}, False{}}, ks, c, h), +ks => c => open => h => hints_more(fails, V.Failed{j, Nil{}, False{}}, ks, c, open, h),
        ks => h => Ok2.known_grow(ks, parts, V.Parts.fine(t1, False{}, Nil{}, x, parts), ones, qs => g => fine_all(t1, qs, False{}, Nil{}, x, parts, m, g), h)}
    case V.Heard{Con{+w, +why}, +sure} V.Tried{_, +x, +parts, +ones, +fails, _, _}:
      +all : List<&2, V.Why> = Con{w, why}
      Grows{
        {==}, {==}, +ks => h => fine_all(Te.free.x(x, j, all), ks, sure, all, x, parts, m, h),
        +ks => +c => h => clear_more(fails, V.Failed{j, all, sure}, ks, c, h), +ks => c => open => h => hints_more(fails, V.Failed{j, all, sure}, ks, c, open, h),
        ks => h => Ok2.known_grow(ks, parts, V.Parts.fine(Te.free.x(x, j, all), sure, all, x, parts), ones, qs => g => fine_all(Te.free.x(x, j, all), qs, sure, all, x, parts, m, g), h)}

# One unit after the other
# ------------------------

def Work.t(w: V.Work) -> V.Tried:
  match w:
    case V.Work.idle{t}:
      t
    case V.Work.run{t, _}:
      t

def want(ws: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, -world: List<&2, Bk.Term>, +x: Sh.Shelf, +parts: Parts(), +ones: Nm.Trie<Oo.One>, -fails: Fails(), +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>) ->
  Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances))>:
  match ws:
    case Nil{}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}
    case Con{V.Want{+ks, +step}, +rest}:
      +all : List<&2, V.Want> = Con{V.Want{ks, step}, rest}
      +n = Nat.max(step, V.Wants.step(rest))
      {\{V.Taken: _ => _ => Grows{{==}, {==}, ks2 => h2 => h2, ks2 => c2 => h2 => h2, ks2 => c2 => open2 => h2 => h2, k2 => h2 => h2}; \{}} : @y2: V.Taken -> Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.taken(y2, world, x, parts, ones, fails, glances))>}(V.Runs.best(runs, n, V.Job.pick(V.Job.of(V.Wants.names(all), n, i, x, parts, ones), u => V.Wants.plain(all, over), ks, n, i, x, parts, ones), Sl.Instance.open(i)))

def work_of(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool) -> Grows<t, Work.t(V.Work.of(t, i, names, over, qs, again))>:
  match t:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances}:
      +t1 = V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(again)), first => Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.then(first, ws, u => t1, i, over, world, x, parts, ones, fails, runs, glances))>, want(ws, i, over, world, x, parts, ones, fails, runs, glances), want(t1, i, over, world, x, parts, ones, fails, runs, glances))

def shown(+shown: List<&2, V.Shown>, t: V.Tried) -> Grows<t, V.Tried.shown(shown, t)>:
  match t:
    case V.Tried{_, _, +parts, +ones, _, _, _}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, ks => h => Ok2.known_read(ks, parts, shown, ones, h)}

def told(y: V.Told, +j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.told(y, j, t)>:
  match y:
    case V.Told{+h, +more}:
      then(t, V.Tried.heard(h, j, t), V.Tried.shown(more, V.Tried.heard(h, j, t)), heard(h, j, t, m), shown(more, V.Tried.heard(h, j, t)))

def few(few: Bool, +ks: Names(), +j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.few(few, ks, j, t)>:
  match few:
    case True{}:
      +u = V.Tried.small(ks, t)
      then(t, V.Tried.small(ks, t), V.Tried.ask(V.Job.again(j, u), u), {\{V.Tried: _ => +x => +parts => +ones => _ => _ => _ => (+ds = Q.Shelf.names(x, ks); Grows{{==}, {==}, ks2 => h => h, ks2 => c => h => h, ks2 => c => open => h => h, +qs => h => Ok2.known_part(qs, parts, ds, True{}, x, V.Ones.part(ds, False{}, x, ones), Ok2.known_part(qs, parts, ds, False{}, x, ones, h))}); \{}} : @t2: V.Tried -> Grows<t2, V.Tried.small(ks, t2)>}(t), told(V.Job.told(V.Job.again(j, u), V.Tried.x(u)), V.Job.again(j, u), u, ({\{V.Tried: _ => _ => _ => _ => _ => _ => _ => m2 => m2; \{}} : @t3: V.Tried -> @m2: Marked(V.Tried.parts(t3)) -> Marked(V.Tried.parts(V.Tried.small(ks, t3)))}(t, m))))
    case False{}:
      heard(V.Job.heard(j, V.Tried.x(t)), j, t, m)

def run(j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.run(j, t)>:
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few(V.Names.few(ks, step, V.Part.ks(p)), ks, j, t, m)

def Worked.t(x: V.Worked) -> V.Tried:
  match x:
    case V.Worked{_, t}:
      t

def t.of2(y: V.Worked & V.Stay) -> V.Tried:
  Worked.t(Pair.fst(V.Worked, V.Stay, y))


def wait(t: V.Tried, -r: V.Run) -> Grows<t, V.Tried.wait(t, r)>:
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, k => h => h}

# A look at a question
# --------------------

def Of(+fs: Fails(), +x: Sh.Shelf, +ks: Names()) -> Bool:
  Te.clear.part(fs, ks, x)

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

def view_of(t: V.Tried, +i: D.Instance, +ks: Names()) -> View<V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks), Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)>:
  match t:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +bad = V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))
      By.bool(Of(fs, x, ks), c2 => View<V.Glance.if(c2, ks, u => V.Tried.hints(t, open, Sp.Names.marked(i), bad, ks, c)), c2, Told(fs, x, i, ks)>, View{{==}, {==}}, View{{==}, {\{True: \{Con: _ => _ => ds2 => {==}; \{Nil: \{Nil: {==}; \{Con: \{Bk.Def: _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{}}}; \{False: hs2 => ds2 => {==}; \{}}} : @told2: Bool -> @hs3: Hints() -> @+ds2: List<&2, Bk.Def> -> {Lt.Last(V.Fuel.if(told2, hs3, u3 => V.Limit.hints(ds2, open), u3 => Te.fuel.first(ks, runs, c, open, ps, ones))) == Lt.Last(hs3) : Bool}}(V.Fails.told(fs, ks, c, open), Told(fs, x, i, ks), V.Part.book(c, x))})

def same_eq(a: Names(), b: Names(), +h: K.Yes(V.Names.same(a, b))) -> {a == b : Names()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : Names()}, h)
    case Con{_, _} Nil{}:
      K.ff({a == b : Names()}, h)
    case Con{+j, +a} Con{+k, +b}:
      %Np.name.eq(j, k, K.and.l(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{_, b} : Names()}
      %same_eq(a, b, K.and.r(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{j, _} : Names()}
      {==}

def Got(+t: V.Tried, +i: D.Instance, +ks: Names()) -> V.Glance:
  V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks)

# the look that is kept, and a new one
def view_get(t: V.Tried, +i: D.Instance, +ks: Names(), h: Sp.Tried.Ok(i, t)) -> View<Got(t, i, ks), Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)>:
  match t h:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, eg}:
      -t4 = V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))
      +t3: V.Tried = V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}
      +t0 : V.Tried = t
      -t1 = V.Glance.of(t0, Sl.Instance.open(i), Sp.Names.marked(i), t4, ks)
      {\{None: h3 => view_of(t0, i, ks); \{Some: \{V.Glance: +js => +clear => +hints => h3 => (-t2: V.Glance = V.Glance{js, clear, hints}; By.bool.of(V.Names.same(js, ks), b => View<V.Glance.pick(b, t2, u => t1), Of(fs, x, ks), Told(fs, x, i, ks)>, eb => {\{Sp.And: _ => eg2 => (%same_eq(js, ks, eb) : View<t2, Of(fs, x, _), Told(fs, x, i, _)>; %Equal.sym(V.Glance, t2, V.Glance.of(t3, Sl.Instance.open(i), Sp.Names.marked(i), t4, js), eg2) : View<_, Of(fs, x, js), Told(fs, x, i, js)>; view_of(t3, i, js)); \{}} : @h2: Sp.Glance.Ok(i, x, fs, t2) -> View<t2, Of(fs, x, ks), Told(fs, x, i, ks)>}(h3), eb => view_of(t0, i, ks))); \{}}; \{}}} : @m2: Maybe<&2, V.Glance> -> @h3: Sp.Maybe.Every(V.Glance, m2, g2 => Sp.Glance.Ok(i, x, fs, g2)) -> View<V.Glance.or(m2, ks, u => t1), Of(fs, x, ks), Told(fs, x, i, ks)>}(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), E.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), eg))

# What is said of a question
# --------------------------

def if_more(b: Bool, b2: Bool, -room: Bool, -room2: Bool, -w: List<&2, Bk.Term>, -w2: List<&2, Bk.Term>, -one: Unit -> V.Say, -two: Unit -> V.Say, i: K.Yes(b) -> K.Yes(b2), go: K.No(b2) -> Sa.More<one(Unit{}), two(Unit{})>) -> Sa.More<V.Say.if(b, room, w, one), V.Say.if(b2, room2, w2, two)>:
  match b b2:
    case _ True{}:
      Sa.More{h => {==}, h => {==}}
    case True{} False{}:
      K.ff(Sa.More<V.Say.if(b, room, w, one), V.Say.if(b2, room2, w2, two)>, i({==}))
    case False{} False{}:
      go({==})

# the same worlds, and then something that says more
def rest_more(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, +room2: Bool, -one: Unit -> V.Say, -two: Unit -> V.Say, h: Sa.More<one(Unit{}), two(Unit{})>) -> Sa.More<V.Tried.say(ts, ks, room, one), V.Tried.say(ts, ks, room2, two)>:
  match ts:
    case Nil{}:
      h
    case Con{+t, +more}:
      if_more(V.Tried.has(t, ks), V.Tried.has(t, ks), room, room2, V.Tried.world(t), V.Tried.world(t), u => V.Tried.say(more, ks, room, one), u => V.Tried.say(more, ks, room2, two), y => y, e => rest_more(more, ks, room, room2, one, two, h))

def goals_more(ok: Bool, -i: D.Instance, -a: Hints(), -b: Hints(), h: K.Yes(Lt.Last(a)) -> K.Yes(Lt.Last(b)), y: K.Yes(Lt.Last(V.Goals.put(ok, i, a)))) -> K.Yes(Lt.Last(V.Goals.put(ok, i, b))):
  match ok:
    case True{}:
      {==}
    case False{}:
      h(y)

def best_more(b: V.Best, +a: Hints(), +c: Hints(), h: K.Yes(Lt.Last(a)) -> K.Yes(Lt.Last(c)), y: K.Yes(Lt.Last(V.Best.put(b, a)))) -> K.Yes(Lt.Last(V.Best.put(b, c))):
  match b:
    case V.Best{_, Some{+x}}:
      Bo.or.map(V.Hint.lasts(x), Lt.Last(a), V.Hint.lasts(x), Lt.Last(c), y, z => z, h)
    case V.Best{_, None{}}:
      h(y)

def turns_more(ts: List<&2, V.Turn>, +ks: Names(), +a: Hints(), +c: Hints(), h: K.Yes(Lt.Last(a)) -> K.Yes(Lt.Last(c)), y: K.Yes(Lt.Last(V.Turns.hints(ts, ks, a)))) -> K.Yes(Lt.Last(V.Turns.hints(ts, ks, c))):
  match ts:
    case Nil{}:
      h(y)
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      +t2 = Te.append.of2(hints, c)
      +t1 = Te.append.of2(hints, a)
      {\{True: y2 => best_more(stay, V.Best.put(split, t1), V.Best.put(split, t2), z => best_more(split, t1, t2, z => O.last_both(hints, a, hints, c, z, z => z, h), z), y2); \{False: y2 => turns_more(more, ks, a, c, h, y2); \{}}} : @b2: Bool -> @y2: K.Yes(Lt.Last(V.Turn.hints.if(b2, u => V.Best.put(stay, V.Best.put(split, t1)), u => V.Turns.hints(more, ks, a)))) -> K.Yes(Lt.Last(V.Turn.hints.if(b2, u => V.Best.put(stay, V.Best.put(split, t2)), u => V.Turns.hints(more, ks, c))))}(V.Names.same(js, ks), y)

def twice_more(m: Maybe<&2, V.Misnamed>, -a: Hints(), -b: Hints(), h: K.Yes(Lt.Last(a)) -> K.Yes(Lt.Last(b)), y: K.Yes(Lt.Last(V.Twice.put(m, a)))) -> K.Yes(Lt.Last(V.Twice.put(m, b))):
  match m:
    case None{}:
      h(y)
    case Some{V.Misnamed{True{}, _}}:
      h(y)
    case Some{V.Misnamed{False{}, _}}:
      h(y)

# what lasts of the first look lasts in the second one, when that one does not say that all is proven
def look_more(-g: V.Glance, -g2: V.Glance, +c: Bool, -c2: Bool, -a: Hints(), -b: Hints(), v: View<g, c, a>, v2: View<g2, c2, b>, e: K.No(Glance.clear(g2)), h: K.Yes(Lt.Last(a)) -> K.Yes(Lt.Last(b)), y: K.Yes(Lt.Last(Glance.hints(g)))) -> K.Yes(Lt.Last(Glance.hints(g2))):
  match v v2:
    case View{_, el} View{ec2, el2}:
      -t1 = Lt.Last(Glance.hints(g2))
      +e2 : K.No(c2) = Equal.trans(Bool, c2, Glance.clear(g2), False{}, Equal.sym(Bool, Glance.clear(g2), c2, ec2), e)
      Bo.to(Lt.Last(b), t1, Equal.sym(Bool, t1, Lt.Last(b), (%e2 : {t1 == Bool.and(Bool.not(_), Lt.Last(b)) : Bool}; el2)), h(K.and.r(Bool.not(c), Lt.Last(a), Bo.to(Lt.Last(Glance.hints(g)), Bool.and(Bool.not(c), Lt.Last(a)), el, y))))

def Hs(+ok: Bool, +i: D.Instance, +turns: List<&2, V.Turn>, +ks: Names(), +g: V.Glance) -> Hints():
  V.Goals.put(ok, i, V.Turns.hints(turns, ks, Glance.hints(g)))

def Ok(+i: D.Instance, +whole: Bool, +ks: Names()) -> Bool:
  Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i))))

def goals_is(g: V.Glance, +i: D.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names()) ->
  {V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks) == V.Say.if(Glance.clear(g), room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{Hs(Ok(i, whole, ks), i, turns, ks, g)})) : V.Say}:
  match g:
    case V.Glance{_, _, _}:
      {==}

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def told_more(+fs: Fails(), +gs: Fails(), +x: Sh.Shelf, +i: D.Instance, +ks: Names(), h: Is(Lt.Last(V.Fails.hints(fs, ks, V.Names.part(ks, x), Sl.Instance.open(i)))) -> Is(Lt.Last(V.Fails.hints(gs, ks, V.Names.part(ks, x), Sl.Instance.open(i)))), y: Is(Lt.Last(Told(fs, x, i, ks)))) -> Is(Lt.Last(Told(gs, x, i, ks))):
  +c = V.Names.part(ks, x)
  +open = Sl.Instance.open(i)
  +names = Sp.Names.marked(i)
  +w = V.Hints.within(V.Hints.bad(Sl.Instance.book(i), names), V.Part.s(c))
  twice_more(V.Names.twice(ks, names), List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), w), List.append(&2, Sl.Hint, V.Fails.hints(gs, ks, c, open), w),
    z => O.last_both(V.Fails.hints(fs, ks, c, open), w, V.Fails.hints(gs, ks, c, open), w, z, h, z => z), y)

def is_eq(-a: Bool, -b: Bool, e: {a == b : Bool}, h: Is(a)) -> Is(b):
  Equal.trans(Bool, b, a, True{}, Equal.sym(Bool, a, b, e), h)

def clear_view(-g: V.Glance, -g2: V.Glance, -c: Bool, -c2: Bool, -a: Hints(), -b: Hints(), v: View<g, c, a>, v2: View<g2, c2, b>, h: Is(c) -> Is(c2), y: Is(Glance.clear(g))) -> Is(Glance.clear(g2)):
  match v v2:
    case View{ec, _} View{ec2, _}:
      is_eq(c2, Glance.clear(g2), Equal.sym(Bool, Glance.clear(g2), c2, ec2), h(is_eq(Glance.clear(g), c, ec, y)))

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
    case V.Ask.bad{_} _:
      Sa.More{h => h, h => h}
    case V.Ask.open{_, _} _:
      Sa.More{h => h, h => h}
    case V.Ask.goals{+ks} Grows{_, ex, _, cl, hs, kp}:
      +c = V.Names.part(ks, V.Tried.x(t))
      if_more(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u)), room, room2, V.Tried.world(t), V.Tried.world(u), v => V.Goals.say(Got(t, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), v => V.Goals.say(Got(u, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks),
        y => known_more(t, u, ks, kp, y), e => goals_say(t, u, i, whole, more, turns, room, room2, ks, view_get(t, i, ks, ht),
          (%ex : View<Got(u, i, ks), Of(V.Tried.fails(u), _, ks), Told(V.Tried.fails(u), _, i, ks)>; view_get(u, i, ks, hu)),
          y => cl(ks, c, y), y => told_more(V.Tried.fails(t), V.Tried.fails(u), V.Tried.x(t), i, ks, z => hs(ks, c, Sl.Instance.open(i), z), y)))
