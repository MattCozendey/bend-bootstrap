import Base
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../impl.bend as C
import ./solver_grow.bend as G
import ./solver_work.bend as W
import ./solver_stay.bend as St
import ./run_clear.bend as Rc
import ./solver_shelf.bend as Sf
import ../shelf.bend as Sh
import ../ones.bend as O
import ./ones_kept.bend as Ok2
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../laws.bend as L
import ../rest.bend as Y
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N

# The work with the core that stays
# =================================
#
# What the work gives is true, the world only grows, and the core that stays still has the book. The core is linear,
# so the three come from one look at the work.

type Went<-i: D.Instance, -t: V.Tried, -r: V.Worked & V.Stay> is Type:
  Went{
    ok: W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, r)), grows: G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, r))>,
    stays: Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, r), i>}

# The steps of the work
# ---------------------

def Given(+i: D.Instance) -> List<&2, Bk.Term>:
  V.World.given(Sl.Instance.open(i), Sl.Instance.book(i))

# the world of t is the one that the book gives
def World.Is(+i: D.Instance, t: V.Tried) -> Data:
  {V.Tried.world(t) == Given(i) : List<&2, Bk.Term>}

def grows_world(-t: V.Tried, -u: V.Tried, -i: D.Instance, g: G.Grows<t, u>, ew: World.Is(i, t)) -> World.Is(i, u):
  match g:
    case G.Grows{e, _, _, _, _, _}:
      Equal.trans(List<&2, Bk.Term>, V.Tried.world(u), V.Tried.world(t), Given(i), e, ew)

def shelf_book(t: V.Tried, +i: D.Instance, h: Sp.Tried.Ok(i, t), ew: World.Is(i, t)) -> {Sh.Shelf.defs(V.Tried.x(t)) == Sp.Stay.book(i) : List<&2, Bk.Def>}:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} Sp.Tried.Of{_, ex, _, _, _, _, _}:
      Equal.trans(List<&2, Bk.Def>, Sh.Shelf.defs(x), D.Instance.fill(i, world), Sp.Stay.book(i), Sf.defs(x, D.Instance.fill(i, world), ex), St.fill_given(i, V.Tried{world, x, parts, ones, fails, runs, glances}, ew))

def shelf_for(t: V.Tried, +i: D.Instance, h: Sp.Tried.Ok(i, t), ew: World.Is(i, t)) -> Sp.Shelf.For<V.Tried.x(t), Sp.Stay.book(i)>:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} Sp.Tried.Of{_, ex, _, _, _, _, _}:
      +ef : {D.Instance.fill(i, world) == Sp.Stay.book(i) : List<&2, Bk.Def>} = St.fill_given(i, V.Tried{world, x, parts, ones, fails, runs, glances}, ew)
      %ef : Sp.Shelf.For<x, _>
      ex

# A 1 that stands stays when the run adds 1s of the core that stays
def set_has(b: Bool, +ones: Nm.Trie<O.One>, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +eb: {Sd.Name.is_eq(k, j) == b : Bool}, h: G.Is(O.Ones.has(ones, k))) ->
  G.Is(O.Ones.has(Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones), k)):
  match b:
    case True{}:
      +e : {k == j : List<&2, Word(8n)>} = Np.name.eq(k, j, eb)
      %Equal.sym(List<&2, Word(8n)>, k, j, e) : G.Is(O.One.stands(Nm.Trie.get(O.One, _, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones))))
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, j, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Some{O.One.kept{}}, Np.get.same(O.One, j, Some{O.One.kept{}}, ones)) : G.Is(O.One.stands(_))
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, O.One>, Nm.Trie.get(O.One, k, Nm.Trie.set(O.One, j, Some{O.One.kept{}}, ones)), Nm.Trie.get(O.One, k, ones), Np.get.other(O.One, k, j, Some{O.One.kept{}}, ones, eb)) : G.Is(O.One.stands(_))
      h

def put_kept(one: Bool, +k: List<&2, Word(8n)>, +ones: Nm.Trie<O.One>, +j: List<&2, Word(8n)>, h: G.Is(O.Ones.has(ones, j))) -> G.Is(O.Ones.has(V.One.kept.put(one, k, ones), j)):
  match one:
    case True{}:
      set_has(Sd.Name.is_eq(j, k), ones, k, j, {==}, h)
    case False{}:
      h

def kept_kept(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>, +j: List<&2, Word(8n)>, h: G.Is(O.Ones.has(ones, j))) -> G.Is(O.Ones.has(V.Ones.kept(ds, bs, old, ones), j)):
  match ds bs:
    case Con{+d, rest} Con{+b, more}:
      +k = L.Def.name(d)
      +one = Bool.and(V.Byte.is_one(b), Bool.not(Y.Marks.has(k, old)))
      kept_kept(rest, more, old, V.One.kept.put(one, k, ones), j, put_kept(one, k, ones, j, h))
    case Nil{} _:
      h
    case Con{_, _} Nil{}:
      h

# what is known of the names ks stays known when the run adds 1s
def known_kept(ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, V.Part>, +ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +old: Nm.Trie<Bool>, +ones: Nm.Trie<O.One>, +h: G.Is(V.Known.all(ks, ps, ones))) ->
  G.Is(V.Known.all(ks, ps, V.Ones.kept(ds, bs, old, ones))):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +a = Bool.or(V.Parts.has(ps, k), O.Ones.has(ones, k))
      K.and.i(Bool.or(V.Parts.has(ps, k), O.Ones.has(V.Ones.kept(ds, bs, old, ones), k)), V.Known.all(rest, ps, V.Ones.kept(ds, bs, old, ones)),
        Ok2.or_kept(V.Parts.has(ps, k), O.Ones.has(ones, k), O.Ones.has(V.Ones.kept(ds, bs, old, ones), k), y => kept_kept(ds, bs, old, ones, k, y), K.and.l(a, V.Known.all(rest, ps, ones), h)),
        known_kept(rest, ps, ds, bs, old, ones, K.and.r(a, V.Known.all(rest, ps, ones), h)))

# A run in the core that stays, or in a new one
# the failure that the core that stays heard is one more
def heard_grows(y: V.Heard, +j: V.Job, -world: List<&2, Bk.Term>, -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -ones2: Nm.Trie<O.One>, +fails: List<&2, V.Failed>, -runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>,
  kno: @ks: List<&2, List<&2, Word(8n)>> -> G.Is(V.Known.all(ks, parts, ones)) -> G.Is(V.Known.all(ks, parts, ones2))) ->
  G.Grows<V.Tried{world, x, parts, ones, fails, runs, glances}, V.Tried.kept.heard(y, j, V.Tried{world, x, parts, ones2, fails, runs, glances})>:
  match y:
    case V.Heard{Nil{}, _}:
      G.Grows{{==}, {==}, ks => h => h, ks => c => h => h, ks => c => open => h => h, kno}
    case V.Heard{Con{+w, +ws}, _}:
      G.Grows{{==}, {==}, ks => h => h, ks => c => h => G.clear_more(fails, V.Failed{j, Con{w, ws}, False{}}, ks, c, h), ks => c => open => h => G.hints_more(fails, V.Failed{j, Con{w, ws}, False{}}, ks, c, open, h), kno}

def kept_grows(+book: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>, +j: V.Job, t: V.Tried) -> G.Grows<t, V.Tried.kept.of(book, bs, j, t)>:
  match t:
    case V.Tried{world, x, +parts, +ones, +fails, runs, glances}:
      +old = V.Part.s(V.Job.old(j))
      heard_grows(V.Heard.of(book, bs, 0n, Nil{}, True{}), j, world, x, parts, ones, V.Ones.kept(book, bs, old, ones), fails, runs, glances,
        ks => h => known_kept(ks, parts, book, bs, old, ones, h))

# the asked defs of a run of the core that stays are defs of its book
def kept_book_in(+asked: List<&2, List<&2, Word(8n)>>, t: V.Tried, +i: D.Instance, h: Sp.Tried.Ok(i, t), ew: World.Is(i, t)) ->
  {Th.Names.within(Sl.Defs.names(V.Kept.book(asked, V.Tried.x(t))), Sl.Defs.names(Sp.Stay.book(i))) == True{} : Bool}:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} Sp.Tried.Of{_, +ex, _, _, _, _, _}:
      +ds = D.Instance.fill(i, world)
      %Equal.sym(List<&2, Bk.Def>, V.Kept.book(asked, x), D.Defs.keep(ds, asked), Sf.take(x, ds, ex, asked)) : {Th.Names.within(Sl.Defs.names(_), Sl.Defs.names(Sp.Stay.book(i))) == True{} : Bool}
      +ef : {D.Instance.fill(i, world) == Sp.Stay.book(i) : List<&2, Bk.Def>} = St.fill_given(i, V.Tried{world, x, parts, ones, fails, runs, glances}, ew)
      %ef : {Th.Names.within(Sl.Defs.names(D.Defs.keep(ds, asked)), Sl.Defs.names(_)) == True{} : Bool}
      Rc.names_in(ds, asked)

# A run in the core that stays, which got the closed part of the book of the names ks, or in a new one. bs: its letters, one
# for each asked def
def kept_by(-r: List<&2, Word(8n)> & C.Core, +j: V.Job, +t: V.Tried, +i: D.Instance, +at: Nm.Trie<U32>, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t), +sf: Sp.Fits(i),
  +hst: {V.Job.stays(j) == True{} : Bool}, +ew: World.Is(i, t), +ks: List<&2, List<&2, Word(8n)>>, +closed: {Sl.Defs.within(D.Defs.keep(Sp.Stay.book(i), ks), ks) == True{} : Bool},
  ea: {at == V.At.of(D.Defs.keep(Sp.Stay.book(i), ks), 0) : Nm.Trie<U32>},
  x: St.Each.Full<D.Defs.keep(Sp.Stay.book(i), ks), V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), r>, -G: V.Tried & V.Stay -> Type,
  k: @y: V.Tried & V.Stay -> Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)) -> G.Grows<t, Pair.fst(V.Tried, V.Stay, y)> -> Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)) ->
    @bs: List<&2, Word(8n)> -> {Pair.fst(V.Tried, V.Stay, y) == V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t) : V.Tried} ->
    {List.length(&2, Word(8n), bs) == List.length(&2, Bk.Def, V.Kept.book(V.Job.asked(j), V.Tried.x(t))) : Nat} -> G(y)) ->
  G(V.Tried.kept(r, j, t, at)):
  match x:
    case St.Each.Full{+bs, c, e, said, el, a}:
      +book = V.Kept.book(V.Job.asked(j), V.Tried.x(t))
      %Equal.sym(List<&2, Word(8n)> & C.Core, r, (bs, c), e) : G(V.Tried.kept(_, j, t, at))
      k((V.Tried.kept.of(book, bs, j, t), V.Stay.kept{c, at}), St.kept_of_ok(bs, j, t, i, hj, h, sf, hst, ew, ks, closed, said), kept_grows(book, bs, j, t),
        Sp.Stay.Part{ks, closed, St.after_stay(c, at, D.Defs.keep(Sp.Stay.book(i), ks), a, ea), sf}, sf, bs, {==}, el)

# the run that the core that stays makes again has what the run had to be served there
def stays_again(j: V.Job, t: V.Tried) -> {V.Job.stays(V.Job.again(j, t)) == V.Job.stays(j) : Bool}:
  match j t:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

def asked_again(j: V.Job, t: V.Tried) -> {V.Job.asked(V.Job.again(j, t)) == V.Job.asked(j) : List<&2, List<&2, Word(8n)>>}:
  match j t:
    case V.Job{_, _, _, _, _, _} V.Tried{_, _, _, _, _, _, _}:
      {==}

# the defs that a job knows are a marked part
def job_marked(j: V.Job, +i: D.Instance, +world: List<&2, Bk.Term>, +x: Sh.Shelf, h: Sp.Job.Ok(i, world, x, j)) -> Sp.Part.Marked(V.Job.old(j)):
  match j h:
    case V.Job{_, _, _, _, _, _} Sp.And{_, Sp.And{Sp.And{mo, _}, _}}:
      mo

# the run in the core that stays when it has an index for each asked name, or in a new one
def held_by(held: Bool, +j: V.Job, +t: V.Tried, +i: D.Instance, c: C.Core, +at: Nm.Trie<U32>, +eh: {V.Names.held(V.Job.asked(j), at) == held : Bool}, +es: {V.Job.stays(j) == True{} : Bool},
  +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<V.Stay.kept{c, at}, i>, +sf: Sp.Fits(i), +ew: World.Is(i, t), -G: V.Tried & V.Stay -> Type,
  k: @y: V.Tried & V.Stay -> Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)) -> G.Grows<t, Pair.fst(V.Tried, V.Stay, y)> -> Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)) -> G(y)) ->
  G(V.Job.held(held, j, t, c, at)):
  match held:
    case True{}:
      match hs:
        case Sp.Stay.Part{+ks, +closed, ok, _}:
          +ds = Sp.Stay.book(i)
          +p = D.Defs.keep(ds, ks)
          +ka = St.stay_kept(c, at, p, ok)
          +ea : {at == V.At.of(p, 0) : Nm.Trie<U32>} = St.Kept.Is.ea(p, c, at, ka)
          +j2 = V.Job.again(j, t)
          +hj2 = W.again_ok(j, i, t, hj, h)
          +e2 = Equal.trans(Bool, V.Job.stays(j2), V.Job.stays(j), True{}, stays_again(j, t), es)
          +hd : {V.Names.held(V.Job.asked(j2), V.At.of(p, 0)) == True{} : Bool} =
            (%Equal.sym(List<&2, List<&2, Word(8n)>>, V.Job.asked(V.Job.again(j, t)), V.Job.asked(j), asked_again(j, t)) : {V.Names.held(_, V.At.of(p, 0)) == True{} : Bool}; (%ea : {V.Names.held(V.Job.asked(j), _) == True{} : Bool}; eh))
          kept_by(V.Kept.job(j2, V.Tried.x(t), at, c), j2, t, i, at, hj2, h, sf, e2, ew, ks, closed, ea,
            St.kept_job_full(j2, V.Tried.x(t), p, c, at, ka, St.fit_keep(ds, ks, St.fits_fit(i, sf)), St.held_book_in(V.Job.asked(j2), V.Tried.x(t), ds, shelf_for(t, i, h, ew), p, hd),
              job_marked(j2, i, V.Tried.world(t), V.Tried.x(t), hj2)), G,
            y => ht => g => hs2 => sf2 => bs => eb => hb => k(y, ht, g, hs2, sf2))
    case False{}:
      k((V.Tried.run(j, t), V.Stay.kept{c, at}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf)

def ran_by(stays: Bool, +j: V.Job, +t: V.Tried, +i: D.Instance, st: V.Stay, +es: {V.Job.stays(j) == stays : Bool}, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: World.Is(i, t), -G: V.Tried & V.Stay -> Type,
  k: @y: V.Tried & V.Stay -> Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)) -> G.Grows<t, Pair.fst(V.Tried, V.Stay, y)> -> Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)) -> G(y)) ->
  G(V.Job.ran(stays, j, t, st)):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      held_by(V.Names.held(V.Job.asked(j), at), j, t, i, c, at, {==}, es, hj, h, hs, sf, ew, G, k)
    case True{} V.Stay.none{}:
      k((V.Tried.run(j, t), V.Stay.none{}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf)
    case False{} V.Stay.kept{c, at}:
      k((V.Tried.run(j, t), V.Stay.kept{c, at}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf)
    case False{} V.Stay.none{}:
      k((V.Tried.run(j, t), V.Stay.none{}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf)

def work_ran(y: V.Tried & V.Stay, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool,
  ht: Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)), g: G.Grows<t, Pair.fst(V.Tried, V.Stay, y)>, hs: Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i>, sf: St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.ran(y, i, names, over, qs, again)):
  match y:
    case (+u, st):
      k((V.Work.of(u, i, names, over, qs, again), st), W.work_of(u, i, names, over, qs, again, ht), G.then(t, u, G.Work.t(V.Work.of(u, i, names, over, qs, again)), g, G.work_of(u, i, names, over, qs, again)), hs, sf)

# one more unit is paid
def pay_by(r: V.Run, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: World.Is(i, t), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.pay(r, t, i, names, over, qs, again, st)):
  match r hr:
    case V.Run{+j, 1n+(1n++left)} Sp.And{hj, fits}:
      k((V.Work.run{t, V.Run{j, 1n+left}}, st), Sp.And{h, Sp.And{hj, N.fits.pred(32n, 1n+left, fits)}}, G.same(t), hs, sf)
    case V.Run{+j, 1n} Sp.And{hj, _}:
      ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => work_ran(y, t, i, names, over, qs, again, ht, g, hs2, sf2, G, k))
    case V.Run{+j, 0n} Sp.And{hj, _}:
      ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => work_ran(y, t, i, names, over, qs, again, ht, g, hs2, sf2, G, k))

def paid_by(m: Nat, y: V.Work & V.Stay, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool,
  hw: W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)), g: G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))>, hs: Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i>, sf: St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)), +ew: World.Is(i, t),
  -G: V.Worked & V.Stay -> Type,
  rec: @w2: V.Work -> @st2: V.Stay -> W.Work.Ok(i, w2) -> Sp.Stay.Part<st2, i> -> St.Stay.Fits(i, st2) -> World.Is(i, G.Work.t(w2)) ->
    (@z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, z), i> -> G(z)) ->
    G(V.Work.go(m, w2, i, names, over, qs, again, st2)),
  k: @z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, z), i> -> G(z)) ->
  G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))):
  match y g:
    case (+w2, st2) G.Grows{+e, ex, ps, cl, hh, kn}:
      rec(w2, st2, hw, hs, sf, Equal.trans(List<&2, Bk.Term>, V.Tried.world(G.Work.t(w2)), V.Tried.world(t), Given(i), e, ew),
        z => hz => g2 => hs3 => k(z, hz, G.then(t, G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.Grows{e, ex, ps, cl, hh, kn}, g2), hs3))

def go_by(n: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, st: V.Stay, h: W.Work.Ok(i, w),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: World.Is(i, G.Work.t(w)), -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> G(y)) ->
  G(V.Work.go(n, w, i, names, over, qs, again, st)):
  match n w h:
    case n V.Work.idle{+t} h:
      k((V.Worked{n, t}, st), h, G.same(t), hs)
    case 0n V.Work.run{+t, +r} Sp.And{h, hr}:
      k((V.Worked{0n, V.Tried.wait(t, r)}, st), W.wait(t, r, i, h, hr), G.wait(t, r), hs)
    case 1n++m V.Work.run{+t, +r} Sp.And{h, hr}:
      pay_by(r, t, i, names, over, qs, again, st, h, hr, hs, sf, ew, y => G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))),
        y => hw => g => hs2 => sf2 => paid_by(m, y, t, i, names, over, qs, again, hw, g, hs2, sf2, ew, G,
          w2 => st2 => hw2 => hs3 => sf3 => ew2 => k2 => go_by(m, w2, i, names, over, qs, again, st2, hw2, hs3, sf3, ew2, G, k2), k))

def all_go(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +h: Sp.Tried.Ok(i, t), +ew: World.Is(i, t), -r: V.Stay,
  o: St.Or.Is<i, r>, -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> G(y)) ->
  G(V.Work.go(n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, r)):
  match o:
    case St.Or.Is{st, e, hs, sf}:
      +w = V.Work.of(t, i, names, over, qs, again)
      %Equal.sym(V.Stay, r, st, e) : G(V.Work.go(n, w, i, names, over, qs, again, _))
      go_by(n, w, i, names, over, qs, again, st, W.work_of(t, i, names, over, qs, again, h), hs, sf,
        grows_world(t, G.Work.t(w), i, G.work_of(t, i, names, over, qs, again), ew), G,
        z => hz => g => hs2 => k(z, hz, G.then(t, G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.work_of(t, i, names, over, qs, again), g), hs2))

def all_of(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay,
  +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>, sf: St.Stay.Fits(i, st),
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool}, +ew: World.Is(i, t), -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> G(y)) ->
  G(V.Work.go(n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, V.Stay.or(fits, st, V.Tried.x(t), u => V.Asks.names(qs, names)))):
  +ks = V.Asks.names(qs, names)
  +fi = V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)))
  all_go(n, t, i, names, over, qs, again, h, ew, V.Stay.or(fits, st, V.Tried.x(t), u => ks),
    St.or_is(fits, st, V.Tried.x(t), u => ks, i, u => St.fresh_part(V.Tried.x(t), ks, i, shelf_for(t, i, h, ew), Equal.trans(Bool, fi, fits(Unit{}), True{}, Equal.sym(Bool, fits(Unit{}), fi, hf), u)), hs, hf, sf), G, k)

# The same for any use G of the work: k gets the work with its facts. The work takes st once
def all_by(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay,
  h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>, sf: St.Stay.Fits(i, st),
  hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>},
  -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> G(y)) ->
  G(V.Work.all(n, t, i, names, over, qs, again, fits, st)):
  match n:
    case 0n:
      k((V.Worked{0n, t}, st), h, G.same(t), hs)
    case 1n+m:
      all_of(1n+m, t, i, names, over, qs, again, fits, st, h, hs, sf, hf, ew, G, k)

def all(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, fits: Unit -> Bool, st: V.Stay,
  h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>, sf: St.Stay.Fits(i, st),
  hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}) ->
  Went<i, t, V.Work.all(n, t, i, names, over, qs, again, fits, st)>:
  all_by(n, t, i, names, over, qs, again, fits, st, h, hs, sf, hf, ew, y => Went<i, t, y>, y => ok => g => s => Went{ok, g, s})
