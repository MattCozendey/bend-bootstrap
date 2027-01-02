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

# a name of a list whose names all are in the set
def in_has(ks: Names(), +s: Nm.Trie<Bool>, +k: Name(), +hi: Is(Y.Names.in(ks, s)), h: Is(Th.Names.has(ks, k))) -> Is(Y.Marks.has(k, s)):
  match ks:
    case Nil{}:
      K.ff(Is(Y.Marks.has(k, s)), h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: Is(Bool.or(b, Th.Names.has(rest, k))) -> Is(Y.Marks.has(k, s)), e => h2 => (%Np.name.eq(j, k, e) : Is(Y.Marks.has(_, s)); K.and.l(Y.Marks.has(j, s), Y.Names.in(rest, s), hi)), e => h2 => in_has(rest, s, k, K.and.r(Y.Marks.has(j, s), Y.Names.in(rest, s), hi), h2))(h)

def out_has(ps: Parts(), +p: V.Part, +k: Name(), m: Marked(ps), h: Is(V.Parts.has(ps, k))) -> Is(Bool.or(V.Part.has(p, k), V.Parts.has(V.Parts.out(ps, p), k))):
  match ps m:
    case Nil{} _:
      Lt.or_right(V.Part.has(p, k), False{}, h)
    case Con{+x, +rest} Sp.And{mx, mr}:
      {\{True: \{True: el2 => eb2 => h4 => Lt.or_left(V.Part.has(p, k), V.Parts.has(V.Parts.out(rest, p), k), {\{V.Part: +ks => _ => \{V.Part: _ => +r2 => m2 => hl2 => h2 => in_has(ks, r2, k, hl2, Equal.trans(Bool, Th.Names.has(ks, k), Y.Marks.has(k, V.Marks.of(ks)), True{}, Equal.sym(Bool, Y.Marks.has(k, V.Marks.of(ks)), Th.Names.has(ks, k), Ck.marks(ks, k)), (%m2 : Is(Y.Marks.has(k, _)); h2))); \{}}; \{}} : @x2: V.Part -> @p2: V.Part -> @m3: Sp.Part.Marked(x2) -> @hl2: Is(V.Part.is_less(x2, p2)) -> @h2: Is(V.Part.has(x2, k)) -> Is(V.Part.has(p2, k))}(x, p, mx, el2, eb2)); \{False: el2 => eb2 => h4 => out_has(rest, p, k, mr, h4); \{}}}; \{False: \{True: el2 => eb2 => h4 => Lt.or_right(V.Part.has(p, k), Bool.or(V.Part.has(x, k), V.Parts.has(V.Parts.out(rest, p), k)), Lt.or_left(V.Part.has(x, k), V.Parts.has(V.Parts.out(rest, p), k), eb2)); \{False: el2 => eb2 => h4 => {\{True: _ => h3 => {==}; \{False: \{True: h3 => {==}; \{False: h3 => h3; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @h3: Is(Bool.or(a2, V.Parts.has(V.Parts.out(rest, p), k))) -> Is(Bool.or(a2, Bool.or(b2, V.Parts.has(V.Parts.out(rest, p), k))))}(V.Part.has(p, k), V.Part.has(x, k), out_has(rest, p, k, mr, h4)); \{}}}; \{}}} : @less2: Bool -> @b3: Bool -> @el2: {V.Part.is_less(x, p) == less2 : Bool} -> @eb2: {V.Part.has(x, k) == b3 : Bool} -> @h4: Is(Bool.or(b3, V.Parts.has(rest, k))) -> Is(Bool.or(V.Part.has(p, k), V.Parts.has(V.Parts.out.if(less2, x, V.Parts.out(rest, p)), k)))}(V.Part.is_less(x, p), V.Part.has(x, k), {==}, {==}, h)

def both_in(a: Bool, -b: Bool, -c: Bool, -d: Bool, h: Is(Bool.and(a, b)), l: Is(a) -> Is(c), r: Is(b) -> Is(d)) -> Is(Bool.and(c, d)):
  match a:
    case True{}:
      %Equal.sym(Bool, c, a, l({==})) : Is(Bool.and(_, d))
      r(h)
    case False{}:
      K.ff(Is(Bool.and(c, d)), h)

def add_all(ks: Names(), +p: V.Part, +ps: Parts(), +m: Marked(ps), h: Is(V.Parts.all(ks, ps))) -> Is(V.Parts.all(ks, V.Parts.add(p, ps))):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      both_in(V.Parts.has(ps, k), V.Parts.all(rest, ps), V.Parts.has(V.Parts.add(p, ps), k), V.Parts.all(rest, V.Parts.add(p, ps)), h, x => out_has(ps, p, k, m, x), x => add_all(rest, p, ps, m, x))

def fine_all(+js: Names(), +ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +ps: Parts(), m: Marked(ps), +h: Is(V.Parts.all(ks, ps))) -> Is(V.Parts.all(ks, V.Parts.fine(js, sure, why, x, ps))):
  match js:
    case Nil{}:
      h
    case Con{+k, +rest}:
      By.bool(Bool.and(sure, Bool.and(Bool.not(V.Whys.meet(why, V.Marks.of(js))), Y.Index.is_closed(Sh.Shelf.x(x), js, V.Marks.of(js)))), b => Is(V.Parts.all(ks, V.Parts.put(b, V.Part.of(js), ps))), add_all(ks, V.Part.of(js), ps, m, h), h)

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
        +ks => +h => Ok2.known_grow(ks, parts, V.Parts.add(V.Job.p(j), parts), ones, +qs => g => add_all(qs, V.Job.p(j), parts, m, g), h)}
    case V.Heard{Nil{}, False{}} V.Tried{_, +x, +parts, +ones, +fails, _, _}:
      Grows{
        {==}, {==}, +ks => h => fine_all(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{}), ks, False{}, Nil{}, x, parts, m, h),
        +ks => +c => h => clear_more(fails, V.Failed{j, Nil{}, False{}}, ks, c, h), +ks => +c => +open => h => hints_more(fails, V.Failed{j, Nil{}, False{}}, ks, c, open, h),
        +ks => +h => Ok2.known_grow(ks, parts, V.Parts.fine(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{}), False{}, Nil{}, x, parts), ones, +qs => g => fine_all(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), Nm.Trie.empty{}), qs, False{}, Nil{}, x, parts, m, g), h)}
    case V.Heard{Con{+w, +why}, +sure} V.Tried{_, +x, +parts, +ones, +fails, _, _}:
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
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(again)), first => Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, Work.t(V.Work.then(first, ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances))>, want(ws, i, over, world, x, parts, ones, fails, runs, glances), want(V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances))

def shown(+shown: List<&2, V.Shown>, t: V.Tried) -> Grows<t, V.Tried.shown(shown, t)>:
  match t:
    case V.Tried{_, _, +parts, +ones, _, _, _}:
      Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, +ks => +h => Ok2.known_read(ks, parts, shown, ones, h)}

def told(y: V.Told, +j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.told(y, j, t)>:
  match y:
    case V.Told{+h, +more}:
      then(t, V.Tried.heard(h, j, t), V.Tried.shown(more, V.Tried.heard(h, j, t)), heard(h, j, t, m), shown(more, V.Tried.heard(h, j, t)))

def ask(+j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.ask(j, t)>:
  told(V.Job.told(j, V.Tried.x(t)), j, t, m)

def few(few: Bool, +ks: Names(), +j: V.Job, +t: V.Tried, m: Marked(V.Tried.parts(t))) -> Grows<t, V.Tried.few(few, ks, j, t)>:
  match few:
    case True{}:
      +u = V.Tried.small(ks, t)
      then(t, V.Tried.small(ks, t), V.Tried.ask(V.Job.again(j, u), u), {\{V.Tried: _ => +x => +parts => +ones => _ => _ => _ => (+ds = Q.Shelf.names(x, ks); Grows{{==}, {==}, ks2 => h => h, ks2 => c => h => h, ks2 => c => open => h => h, +qs => +h => Ok2.known_part(qs, parts, ds, True{}, x, V.Ones.part(ds, False{}, x, ones), Ok2.known_part(qs, parts, ds, False{}, x, ones, h))}); \{}} : @t2: V.Tried -> Grows<t2, V.Tried.small(ks, t2)>}(t), ask(V.Job.again(j, u), u, {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => m2 => m2; \{}} : @t3: V.Tried -> @m2: Marked(V.Tried.parts(t3)) -> Marked(V.Tried.parts(V.Tried.small(ks, t3)))}(t, m)))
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

def view_of(t: V.Tried, +i: D.Instance, +ks: Names()) -> View<V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks), Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)>:
  match t:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +bad = V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))
      By.bool(Of(fs, x, ks), c2 => View<V.Glance.if(c2, ks, u => V.Tried.hints(t, open, Sp.Names.marked(i), bad, ks, c)), c2, Told(fs, x, i, ks)>, View{{==}, {==}}, View{{==}, {\{True: \{Con: _ => _ => +ds2 => {==}; \{Nil: \{Nil: {==}; \{Con: \{Bk.Def: _ => _ => _ => _ => _ => {==}; \{}}; \{}}}; \{}}}; \{False: hs2 => +ds2 => {==}; \{}}} : @told2: Bool -> @hs3: Hints() -> @+ds2: List<&2, Bk.Def> -> {Lt.Last(V.Fuel.if(told2, hs3, u3 => V.Limit.hints(ds2, open), u3 => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c)))))})) == Lt.Last(hs3) : Bool}}(V.Fails.told(fs, ks, c, open), Told(fs, x, i, ks), V.Part.book(c, x))})

def same_eq(a: Names(), b: Names(), +h: Is(V.Names.same(a, b))) -> {a == b : Names()}:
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
      +t0 : V.Tried = t
      {\{None: h3 => view_of(t0, i, ks); \{Some: \{V.Glance: +js => +clear => +hints => h3 => By.bool.of(V.Names.same(js, ks), b => View<V.Glance.pick(b, V.Glance{js, clear, hints}, u => V.Glance.of(t0, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks)), Of(fs, x, ks), Told(fs, x, i, ks)>, eb => {\{Sp.And: _ => eg2 => (%same_eq(js, ks, eb) : View<V.Glance{js, clear, hints}, Of(fs, x, _), Told(fs, x, i, _)>; %Equal.sym(V.Glance, V.Glance{js, clear, hints}, V.Glance.of(V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), js), eg2) : View<_, Of(fs, x, js), Told(fs, x, i, js)>; view_of(V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}, i, js)); \{}} : @h2: Sp.Glance.Ok(i, x, fs, V.Glance{js, clear, hints}) -> View<V.Glance{js, clear, hints}, Of(fs, x, ks), Told(fs, x, i, ks)>}(h3), eb => view_of(t0, i, ks)); \{}}; \{}}} : @m2: Maybe<&2, V.Glance> -> @h3: Sp.Maybe.Every(V.Glance, m2, g2 => Sp.Glance.Ok(i, x, fs, g2)) -> View<V.Glance.or(m2, ks, u => V.Glance.of(t0, Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), ks)), Of(fs, x, ks), Told(fs, x, i, ks)>}(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), E.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), eg))

# What is said of a question
# --------------------------

def if_more(b: Bool, b2: Bool, -room: Bool, -room2: Bool, -w: List<&2, Bk.Term>, -w2: List<&2, Bk.Term>, -one: Unit -> V.Say, -two: Unit -> V.Say, i: Is(b) -> Is(b2), go: {b2 == False{} : Bool} -> Sa.More<one(Unit{}), two(Unit{})>) -> Sa.More<V.Say.if(b, room, w, one), V.Say.if(b2, room2, w2, two)>:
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

def turns_more(ts: List<&2, V.Turn>, +ks: Names(), +a: Hints(), +c: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(c)), y: Is(Lt.Last(V.Turns.hints(ts, ks, a)))) -> Is(Lt.Last(V.Turns.hints(ts, ks, c))):
  match ts:
    case Nil{}:
      h(y)
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      {\{True: y2 => best_more(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, a)), V.Best.put(split, List.append(&2, Sl.Hint, hints, c)), z => best_more(split, List.append(&2, Sl.Hint, hints, a), List.append(&2, Sl.Hint, hints, c), z => O.last_both(hints, a, hints, c, z, z => z, h), z), y2); \{False: y2 => turns_more(more, ks, a, c, h, y2); \{}}} : @b2: Bool -> @y2: Is(Lt.Last(V.Turn.hints.if(b2, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, a))), u => V.Turns.hints(more, ks, a)))) -> Is(Lt.Last(V.Turn.hints.if(b2, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, c))), u => V.Turns.hints(more, ks, c))))}(V.Names.same(js, ks), y)

def twice_more(m: Maybe<&2, V.Misnamed>, -a: Hints(), -b: Hints(), h: Is(Lt.Last(a)) -> Is(Lt.Last(b)), y: Is(Lt.Last(V.Twice.put(m, a)))) -> Is(Lt.Last(V.Twice.put(m, b))):
  match m:
    case None{}:
      h(y)
    case Some{V.Misnamed{True{}, _}}:
      h(y)
    case Some{V.Misnamed{False{}, _}}:
      h(y)

def is_eq(-a: Bool, -b: Bool, e: {a == b : Bool}, h: Is(a)) -> Is(b):
  Equal.trans(Bool, b, a, True{}, Equal.sym(Bool, a, b, e), h)

# what lasts of the first look lasts in the second one, when that one does not say that all is proven
def look_more(-g: V.Glance, -g2: V.Glance, +c: Bool, -c2: Bool, -a: Hints(), -b: Hints(), v: View<g, c, a>, v2: View<g2, c2, b>, e: {Glance.clear(g2) == False{} : Bool}, h: Is(Lt.Last(a)) -> Is(Lt.Last(b)), y: Is(Lt.Last(Glance.hints(g)))) -> Is(Lt.Last(Glance.hints(g2))):
  match v v2:
    case View{_, el} View{ec2, el2}:
      +e2 : {c2 == False{} : Bool} = Equal.trans(Bool, c2, Glance.clear(g2), False{}, Equal.sym(Bool, Glance.clear(g2), c2, ec2), e)
      is_eq(Lt.Last(b), Lt.Last(Glance.hints(g2)), Equal.sym(Bool, Lt.Last(Glance.hints(g2)), Lt.Last(b), (%e2 : {Lt.Last(Glance.hints(g2)) == Bool.and(Bool.not(_), Lt.Last(b)) : Bool}; el2)),
        h(K.and.r(Bool.not(c), Lt.Last(a), is_eq(Lt.Last(Glance.hints(g)), Bool.and(Bool.not(c), Lt.Last(a)), el, y))))

def Hs(+ok: Bool, +i: D.Instance, +turns: List<&2, V.Turn>, +ks: Names(), +g: V.Glance) -> Hints():
  V.Goals.put(ok, i, V.Turns.hints(turns, ks, Glance.hints(g)))

def Ok(+i: D.Instance, +whole: Bool, +ks: Names()) -> Bool:
  Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i))))

def goals_is(g: V.Glance, +i: D.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names()) ->
  {V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks) == V.Say.if(Glance.clear(g), room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{Hs(Ok(i, whole, ks), i, turns, ks, g)})) : V.Say}:
  match g:
    case V.Glance{_, _, _}:
      {==}

# what is said of a question when one world grew
def ask_more(a: V.Ask, +t: V.Tried, +u: V.Tried, +i: D.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +room2: Bool, +ht: Sp.Tried.Ok(i, t), +hu: Sp.Tried.Ok(i, u), g: Grows<t, u>) ->
  Sa.More<V.Ask.say(a, i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), whole, t, more, turns, room), V.Ask.say(a, i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), whole, u, more, turns, room2)>:
  match a g:
    case V.Ask.bad{_} _:
      Sa.More{h => h, h => h}
    case V.Ask.open{_, _} _:
      Sa.More{h => h, h => h}
    case V.Ask.goals{+ks} Grows{_, +ex, +_, cl, hs, kp}:
      +c = V.Names.part(ks, V.Tried.x(t))
      if_more(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Known.all(ks, V.Tried.parts(u), V.Tried.ones(u)), room, room2, V.Tried.world(t), V.Tried.world(u), v => V.Goals.say(Got(t, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), v => V.Goals.say(Got(u, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks),
        y => kp(ks, y), e => (+g3 = Got(t, i, ks); +g2 = Got(u, i, ks); +ok = Ok(i, whole, ks); %Equal.sym(V.Say, V.Goals.say(g3, i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), V.Say.if(Glance.clear(g3), room, V.Tried.world(t), u2 => V.Tried.say(more, ks, room, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g3)})), goals_is(g3, i, whole, V.Tried.world(t), more, turns, room, ks)) : Sa.More<_, V.Goals.say(g2, i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks)>; %Equal.sym(V.Say, V.Goals.say(g2, i, Sp.Names.marked(i), whole, V.Tried.world(u), more, turns, room2, ks), V.Say.if(Glance.clear(g2), room2, V.Tried.world(u), u2 => V.Tried.say(more, ks, room2, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g2)})), goals_is(g2, i, whole, V.Tried.world(u), more, turns, room2, ks)) : Sa.More<V.Say.if(Glance.clear(g3), room, V.Tried.world(t), u2 => V.Tried.say(more, ks, room, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g3)})), _>; if_more(Glance.clear(g3), Glance.clear(g2), room, room2, V.Tried.world(t), V.Tried.world(u), u2 => V.Tried.say(more, ks, room, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g3)}), u2 => V.Tried.say(more, ks, room2, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g2)}), y2 => {\{View: ec => _ => \{View: ec2 => _ => is_eq(Of(V.Tried.fails(u), V.Tried.x(t), ks), Glance.clear(g2), Equal.sym(Bool, Glance.clear(g2), Of(V.Tried.fails(u), V.Tried.x(t), ks), ec2), cl(ks, c, is_eq(Glance.clear(g3), Of(V.Tried.fails(t), V.Tried.x(t), ks), ec, y2))); \{}}; \{}} : @v3: View<g3, Of(V.Tried.fails(t), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks)> -> @v22: View<g2, Of(V.Tried.fails(u), V.Tried.x(t), ks), Told(V.Tried.fails(u), V.Tried.x(t), i, ks)> -> Is(Glance.clear(g2))}(view_get(t, i, ks, ht), (%ex : View<Got(u, i, ks), Of(V.Tried.fails(u), _, ks), Told(V.Tried.fails(u), _, i, ks)>; view_get(u, i, ks, hu))), e2 => rest_more(more, ks, room, room2, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g3)}, v2 => V.Say.unknown{Hs(ok, i, turns, ks, g2)}, Sa.More{ y2 => K.ff(Is(False{}), y2), y2 => goals_more(ok, i, V.Turns.hints(turns, ks, Glance.hints(g3)), V.Turns.hints(turns, ks, Glance.hints(g2)), z3 => turns_more(turns, ks, Glance.hints(g3), Glance.hints(g2), z3 => look_more(g3, g2, Of(V.Tried.fails(t), V.Tried.x(t), ks), Of(V.Tried.fails(u), V.Tried.x(t), ks), Told(V.Tried.fails(t), V.Tried.x(t), i, ks), Told(V.Tried.fails(u), V.Tried.x(t), i, ks), view_get(t, i, ks, ht), (%ex : View<Got(u, i, ks), Of(V.Tried.fails(u), _, ks), Told(V.Tried.fails(u), _, i, ks)>; view_get(u, i, ks, hu)), e2, y => (+c2 = V.Names.part(ks, V.Tried.x(t)); +open = Sl.Instance.open(i); +names = Sp.Names.marked(i); +w = V.Hints.within(V.Hints.bad(Sl.Instance.book(i), names), V.Part.s(c2)); twice_more(V.Names.twice(ks, names), List.append(&2, Sl.Hint, V.Fails.hints(V.Tried.fails(t), ks, c2, open), w), List.append(&2, Sl.Hint, V.Fails.hints(V.Tried.fails(u), ks, c2, open), w), z2 => O.last_both(V.Fails.hints(V.Tried.fails(t), ks, c2, open), w, V.Fails.hints(V.Tried.fails(u), ks, c2, open), w, z2, z => hs(ks, c, Sl.Instance.open(i), z), z2 => z2), y)), z3), z3), y2)}))))
