import Base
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
import ./solver_worked.bend as Wd
import ./solver_core.bend as Co
import ./checks_kept.bend as Kk
import ./solver_shelf.bend as Sf
import ../../../Shared/proofs/num.bend as N
import ./ctx.bend as Ctx

# The work with the core that stays, and one more fact of it
# ==========================================================
#
# As Wd.all_by, and k also gets F of the work. U holds of each state that the work comes to: a world that the work
# made (uof), or a run that waits (urun). F holds of what is left when the fuel is out (f0) or when nothing more is
# asked (fidle). The core that stays is linear, so a fact of the work rides this one look at it.

def Qs() -> Data:
  List<&2, D.Question>

def work_ran(~U: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Work -> Data, ~uof: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  y: V.Tried & V.Stay, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool,
  ht: Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)), g: G.Grows<t, Pair.fst(V.Tried, V.Stay, y)>, hs: Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i>, sf: St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> U(i, names, over, qs, Pair.fst(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.ran(y, i, names, over, qs, again)):
  match y:
    case (+u, st):
      k((V.Work.of(u, i, names, over, qs, again), st), W.work_of(u, i, names, over, qs, again, ht), G.then(t, u, G.Work.t(V.Work.of(u, i, names, over, qs, again)), g, G.work_of(u, i, names, over, qs, again)), hs, sf, uof(i, names, over, qs, again, u))

# one more unit is paid
def pay_with(~U: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Work -> Data, ~uof: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  r: V.Run, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> U(i, names, over, qs, Pair.fst(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.pay(r, t, i, names, over, qs, again, st)):
  match r hr:
    case V.Run{+j, 1n+(1n++left)} Sp.And{hj, fits}:
      k((V.Work.run{t, V.Run{j, 1n+left}}, st), Sp.And{h, Sp.And{hj, N.fits.pred(32n, 1n+left, fits)}}, G.same(t), hs, sf, urun(i, names, over, qs, t, V.Run{j, 1n+left}))
    case V.Run{+j, 1n} Sp.And{hj, _}:
      Wd.ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => work_ran(~U, ~uof, y, t, i, names, over, qs, again, ht, g, hs2, sf2, G, k))
    case V.Run{+j, 0n} Sp.And{hj, _}:
      Wd.ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => work_ran(~U, ~uof, y, t, i, names, over, qs, again, ht, g, hs2, sf2, G, k))

def paid_with(~U: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  m: Nat, y: V.Work & V.Stay, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool,
  hw: W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)), g: G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))>, hs: Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i>, sf: St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)), hu: U(i, names, over, qs, Pair.fst(V.Work, V.Stay, y)), +ew: Wd.World.Is(i, t),
  -G: V.Worked & V.Stay -> Type,
  rec: @w2: V.Work -> @st2: V.Stay -> W.Work.Ok(i, w2) -> Sp.Stay.Part<st2, i> -> St.Stay.Fits(i, st2) -> U(i, names, over, qs, w2) -> Wd.World.Is(i, G.Work.t(w2)) ->
    (@z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, z), i> -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, z)) -> G(z)) ->
    G(V.Work.go(m, w2, i, names, over, qs, again, st2)),
  k: @z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, z), i> -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, z)) -> G(z)) ->
  G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))):
  match y g:
    case (+w2, st2) G.Grows{+e, ex, ps, cl, hh, kn}:
      rec(w2, st2, hw, hs, sf, hu, Equal.trans(List<&2, Bk.Term>, V.Tried.world(G.Work.t(w2)), V.Tried.world(t), Wd.Given(i), e, ew),
        z => hz => g2 => hs3 => hf => k(z, hz, G.then(t, G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.Grows{e, ex, ps, cl, hh, kn}, g2), hs3, hf))

def go_with(~U: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  n: Nat, w: V.Work, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, st: V.Stay, h: W.Work.Ok(i, w),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), hu: U(i, names, over, qs, w), +ew: Wd.World.Is(i, G.Work.t(w)), -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.go(n, w, i, names, over, qs, again, st)):
  match n w h:
    case n V.Work.idle{+t} h:
      k((V.Worked{n, t}, st), h, G.same(t), hs, fidle(i, names, over, qs, n, t, hu))
    case 0n V.Work.run{+t, +r} Sp.And{h, hr}:
      k((V.Worked{0n, V.Tried.wait(t, r)}, st), W.wait(t, r, i, h, hr), G.wait(t, r), hs, f0(i, names, over, qs, V.Tried.wait(t, r)))
    case 1n++m V.Work.run{+t, +r} Sp.And{h, hr}:
      pay_with(~U, ~uof, ~urun, r, t, i, names, over, qs, again, st, h, hr, hs, sf, ew, y => G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))),
        y => hw => g => hs2 => sf2 => hu2 => paid_with(~U, ~F, ~uof, ~urun, ~f0, ~fidle, m, y, t, i, names, over, qs, again, hw, g, hs2, sf2, hu2, ew, G,
          w2 => st2 => hw2 => hs3 => sf3 => hu3 => ew2 => k2 => go_with(~U, ~F, ~uof, ~urun, ~f0, ~fidle, m, w2, i, names, over, qs, again, st2, hw2, hs3, sf3, hu3, ew2, G, k2), k))

def all_go(~U: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  n: Nat, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +h: Sp.Tried.Ok(i, t), +ew: Wd.World.Is(i, t), -r: V.Stay,
  o: St.Or.Is<i, r>, -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.go(n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, r)):
  match o:
    case St.Or.Is{st, e, hs, sf}:
      +w = V.Work.of(t, i, names, over, qs, again)
      %Equal.sym(V.Stay, r, st, e) : G(V.Work.go(n, w, i, names, over, qs, again, _))
      go_with(~U, ~F, ~uof, ~urun, ~f0, ~fidle, n, w, i, names, over, qs, again, st, W.work_of(t, i, names, over, qs, again, h), hs, sf, uof(i, names, over, qs, again, t),
        Wd.grows_world(t, G.Work.t(w), i, G.work_of(t, i, names, over, qs, again), ew), G,
        z => hz => g => hs2 => hf => k(z, hz, G.then(t, G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.work_of(t, i, names, over, qs, again), g), hs2, hf))

# The work, with the core that stays, for any use G of it: k gets the work with its facts, and F of it
def all_with(~U: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  n: Nat, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, fits: Unit -> Bool, st: V.Stay,
  +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>},
  -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.all(n, t, i, names, over, qs, again, fits, st)):
  match n:
    case 0n:
      k((V.Worked{0n, t}, st), h, G.same(t), hs, f0(i, names, over, qs, t))
    case 1n+m:
      Co.with_fits(st, i, hs, G(V.Work.all(1n+m, t, i, names, over, qs, again, fits, st)), hs2 => sf => all_go(~U, ~F, ~uof, ~urun, ~f0, ~fidle, 1n+m, t, i, names, over, qs, again, h, ew, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names(qs, names)),
          St.or_is(fits, st, V.Tried.x(t), z => V.Asks.names(qs, names), i, u => St.fresh_part(V.Tried.x(t), V.Asks.names(qs, names), i, Wd.shelf_for(t, i, h, ew), Equal.trans(Bool, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), fits(Unit{}), True{}, Equal.sym(Bool, fits(Unit{}), V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf), u)), hs2, hf, sf), G, k))

# The work, with a fact that holds of each state that it comes to
# ---------------------------------------------------------------
#
# As all_with, for a fact U of each state of the work and the fuel left, that each step keeps: a run that is paid
# (ustep, which is told how the run went) or waits (uwait). ctx is what U and F know besides. F holds of the end.

# what a run j of the core that stays told: the letters bs of the defs of the run, each what a session that got the closed
# part ks of the book ds says of it (said), one for each def (el), each index fits (hf), and the defs of the run are the ones of ds that it
# asked for (ek)
type Kept.Facts<-ds: List<&2, Bk.Def>, -j: V.Job, -t: V.Tried, -u: V.Tried> is Data:
  Kept.Facts{ks: List<&2, List<&2, Word(8n)>>, closed: {Sl.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool},
    bs: List<&2, Word(8n)>, said: Sp.Said.all(D.Defs.keep(ds, ks), V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), bs),
    el: Kk.Len(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs), hf: Kk.Fits.All(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), 0n),
    ek: {V.Kept.book(V.Job.asked(j), V.Tried.x(t)) == D.Defs.keep(ds, V.Job.asked(j)) : List<&2, Bk.Def>},
    e: {u == V.Tried.kept.of(V.Kept.book(V.Job.asked(j), V.Tried.x(t)), bs, j, t) : V.Tried}}

# how a run j went: in a new core, or in the core that stays, which runs j again with what t knows (V.Job.again)
type Ran.Is<-ds: List<&2, Bk.Def>, -j: V.Job, -t: V.Tried, -u: V.Tried> is Data:
  Ran.fresh{e: {u == V.Tried.run(j, t) : V.Tried}}
  Ran.kept{stays: {V.Job.stays(j) == True{} : Bool}, f: Kept.Facts<ds, V.Job.again(j, t), t, u>}

# the defs of a run of the core that stays are the ones of the book that it asked for
def book_keep(+asked: List<&2, List<&2, Word(8n)>>, t: V.Tried, +i: D.Instance, h: Sp.Tried.Ok(i, t), ew: Wd.World.Is(i, t)) ->
  {V.Kept.book(asked, V.Tried.x(t)) == D.Defs.keep(Sp.Stay.book(i), asked) : List<&2, Bk.Def>}:
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} Sp.Tried.Of{_, +ex, _, _, _, _, _}:
      +ds = D.Instance.fill(i, world)
      %St.fill_given(i, V.Tried{world, x, parts, ones, fails, runs, glances}, ew) : {V.Kept.book(asked, x) == D.Defs.keep(_, asked) : List<&2, Bk.Def>}
      Sf.take(x, ds, ex, asked)

def kept_is(-r: List<&2, Word(8n)> & C.Core, +j: V.Job, +t: V.Tried, +i: D.Instance, +at: Nm.Trie<U32>, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t), +sf: Sp.Fits(i),
  +hst: {V.Job.stays(j) == True{} : Bool}, +ew: Wd.World.Is(i, t), +ks: List<&2, List<&2, Word(8n)>>, +closed: {Sl.Defs.within(D.Defs.keep(Sp.Stay.book(i), ks), ks) == True{} : Bool},
  ea: {at == V.At.of(D.Defs.keep(Sp.Stay.book(i), ks), 0) : Nm.Trie<U32>},
  x: St.Each.Full<D.Defs.keep(Sp.Stay.book(i), ks), V.Kept.book(V.Job.asked(j), V.Tried.x(t)), V.Part.s(V.Job.old(j)), r>, -G: V.Tried & V.Stay -> Type,
  k: @y: V.Tried & V.Stay -> Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)) -> G.Grows<t, Pair.fst(V.Tried, V.Stay, y)> -> Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)) -> Kept.Facts<Sp.Stay.book(i), j, t, Pair.fst(V.Tried, V.Stay, y)> -> G(y)) ->
  G(V.Tried.kept(r, j, t, at)):
  match x:
    case St.Each.Full{+bs, c, e, +said, +el, a}:
      +book = V.Kept.book(V.Job.asked(j), V.Tried.x(t))
      %Equal.sym(List<&2, Word(8n)> & C.Core, r, (bs, c), e) : G(V.Tried.kept(_, j, t, at))
      k((V.Tried.kept.of(book, bs, j, t), V.Stay.kept{c, at}), St.kept_of_ok(bs, j, t, i, hj, h, sf, hst, ew, ks, closed, said), Wd.kept_grows(book, bs, j, t),
        Sp.Stay.Part{ks, closed, St.after_stay(c, at, D.Defs.keep(Sp.Stay.book(i), ks), a, ea), sf}, sf,
        Kept.Facts{ks, closed, bs, said, el, (%Equal.sym(List<&2, Bk.Def>, V.Kept.book(V.Job.asked(j), V.Tried.x(t)), D.Defs.keep(Sp.Stay.book(i), V.Job.asked(j)), book_keep(V.Job.asked(j), t, i, h, ew)) : Kk.Fits.All(_, 0n); Kk.keep_fits(Sp.Stay.book(i), V.Job.asked(j), St.fits_fit(i, sf))), book_keep(V.Job.asked(j), t, i, h, ew), {==}})

# the run in the core that stays when it has an index for each asked name, or in a new one
def held_is(held: Bool, +j: V.Job, +t: V.Tried, +i: D.Instance, c: C.Core, +at: Nm.Trie<U32>, +eh: {V.Names.held(V.Job.asked(j), at) == held : Bool}, +es: {V.Job.stays(j) == True{} : Bool},
  +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<V.Stay.kept{c, at}, i>, +sf: Sp.Fits(i), +ew: Wd.World.Is(i, t), -G: V.Tried & V.Stay -> Type,
  k: @y: V.Tried & V.Stay -> Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)) -> G.Grows<t, Pair.fst(V.Tried, V.Stay, y)> -> Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)) -> Ran.Is<Sp.Stay.book(i), j, t, Pair.fst(V.Tried, V.Stay, y)> -> G(y)) ->
  G(V.Job.held(held, j, t, c, at)):
  match held:
    case True{}:
      match hs:
        case Sp.Stay.Part{+ks, +closed, ok, _}:
          +ds = Sp.Stay.book(i)
          +p = D.Defs.keep(ds, ks)
          +ka = St.stay_kept(c, at, p, ok)
          +ea = St.Kept.Is.ea(p, c, at, ka)
          +j2 = V.Job.again(j, t)
          +hj2 = W.again_ok(j, i, t, hj, h)
          +e2 = Equal.trans(Bool, V.Job.stays(j2), V.Job.stays(j), True{}, Wd.stays_again(j, t), es)
          +hd : {V.Names.held(V.Job.asked(j2), V.At.of(p, 0)) == True{} : Bool} =
            (%Equal.sym(List<&2, List<&2, Word(8n)>>, V.Job.asked(V.Job.again(j, t)), V.Job.asked(j), Wd.asked_again(j, t)) : {V.Names.held(_, V.At.of(p, 0)) == True{} : Bool}; (%ea : {V.Names.held(V.Job.asked(j), _) == True{} : Bool}; eh))
          kept_is(V.Kept.job(j2, V.Tried.x(t), at, c), j2, t, i, at, hj2, h, sf, e2, ew, ks, closed, ea,
            St.kept_job_full(j2, V.Tried.x(t), p, c, at, ka, St.fit_keep(ds, ks, St.fits_fit(i, sf)), St.held_book_in(V.Job.asked(j2), V.Tried.x(t), ds, Wd.shelf_for(t, i, h, ew), p, hd),
              Wd.job_marked(j2, i, V.Tried.world(t), V.Tried.x(t), hj2)), G,
            y => ht => g => hs2 => sf2 => f => k(y, ht, g, hs2, sf2, Ran.kept{es, f}))
    case False{}:
      k((V.Tried.run(j, t), V.Stay.kept{c, at}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf, Ran.fresh{{==}})

def ran_is(stays: Bool, +j: V.Job, +t: V.Tried, +i: D.Instance, st: V.Stay, +es: {V.Job.stays(j) == stays : Bool}, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t), -G: V.Tried & V.Stay -> Type,
  k: @y: V.Tried & V.Stay -> Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)) -> G.Grows<t, Pair.fst(V.Tried, V.Stay, y)> -> Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)) -> Ran.Is<Sp.Stay.book(i), j, t, Pair.fst(V.Tried, V.Stay, y)> -> G(y)) ->
  G(V.Job.ran(stays, j, t, st)):
  match stays st:
    case True{} V.Stay.kept{c, +at}:
      held_is(V.Names.held(V.Job.asked(j), at), j, t, i, c, at, {==}, es, hj, h, hs, sf, ew, G, k)
    case True{} V.Stay.none{}:
      k((V.Tried.run(j, t), V.Stay.none{}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf, Ran.fresh{{==}})
    case False{} V.Stay.kept{c, at}:
      k((V.Tried.run(j, t), V.Stay.kept{c, at}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf, Ran.fresh{{==}})
    case False{} V.Stay.none{}:
      k((V.Tried.run(j, t), V.Stay.none{}), W.run_ok(j, i, t, hj, h), G.run(j, t, G.Tried.marked(i, t, h)), hs, sf, Ran.fresh{{==}})

def work_go(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data,
  ~ustep: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> @u: V.Tried -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Ran.Is<Sp.Stay.book(i), j, t, u> -> U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)),
  ~uwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}}) -> U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}),
  ~fidle: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(c, i, names, over, qs, n, V.Work.idle{t}) -> F(c, i, names, over, qs, V.Worked{n, t}),
  ~fwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(c, i, names, over, qs, 0n, V.Work.run{t, r}) -> F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}),
  +ctx: Cx, +m: Nat, +l: Nat, +j: V.Job, y: V.Tried & V.Stay, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, hu: U(ctx, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}),
  ht: Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)), g: G.Grows<t, Pair.fst(V.Tried, V.Stay, y)>, hs: Sp.Stay.Part<Pair.snd(V.Tried, V.Stay, y), i>, sf: St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)), ri: Ran.Is<Sp.Stay.book(i), j, t, Pair.fst(V.Tried, V.Stay, y)>, -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> U(ctx, i, names, over, qs, m, Pair.fst(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.ran(y, i, names, over, qs, again)):
  match y ri:
    case (+u, st) ri:
      k((V.Work.of(u, i, names, over, qs, again), st), W.work_of(u, i, names, over, qs, again, ht), G.then(t, u, G.Work.t(V.Work.of(u, i, names, over, qs, again)), g, G.work_of(u, i, names, over, qs, again)), hs, sf,
        ustep(ctx, i, names, over, qs, again, m, t, j, l, u, hu, ri))

def pay_go(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data,
  ~ustep: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> @u: V.Tried -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Ran.Is<Sp.Stay.book(i), j, t, u> -> U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)),
  ~uwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}}) -> U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}),
  ~fidle: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(c, i, names, over, qs, n, V.Work.idle{t}) -> F(c, i, names, over, qs, V.Worked{n, t}),
  ~fwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(c, i, names, over, qs, 0n, V.Work.run{t, r}) -> F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}),
  +ctx: Cx, +m: Nat, r: V.Run, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t), hu: U(ctx, i, names, over, qs, 1n+m, V.Work.run{t, r}), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i> -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> U(ctx, i, names, over, qs, m, Pair.fst(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.pay(r, t, i, names, over, qs, again, st)):
  match r hr hu:
    case V.Run{+j, 1n+(1n++left)} Sp.And{hj, fits} hu:
      k((V.Work.run{t, V.Run{j, 1n+left}}, st), Sp.And{h, Sp.And{hj, N.fits.pred(32n, 1n+left, fits)}}, G.same(t), hs, sf, uwait(ctx, i, names, over, qs, m, t, j, left, hu))
    case V.Run{+j, 1n} Sp.And{hj, _} hu:
      ran_is(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => ri => work_go(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, m, 1n, j, y, t, i, names, over, qs, again, hu, ht, g, hs2, sf2, ri, G, k))
    case V.Run{+j, 0n} Sp.And{hj, _} hu:
      ran_is(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => ri => work_go(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, m, 0n, j, y, t, i, names, over, qs, again, hu, ht, g, hs2, sf2, ri, G, k))

def paid_go(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data,
  ~ustep: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> @u: V.Tried -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Ran.Is<Sp.Stay.book(i), j, t, u> -> U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)),
  ~uwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}}) -> U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}),
  ~fidle: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(c, i, names, over, qs, n, V.Work.idle{t}) -> F(c, i, names, over, qs, V.Worked{n, t}),
  ~fwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(c, i, names, over, qs, 0n, V.Work.run{t, r}) -> F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}),
  +ctx: Cx, m: Nat, y: V.Work & V.Stay, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool,
  hw: W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)), g: G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))>, hs: Sp.Stay.Part<Pair.snd(V.Work, V.Stay, y), i>, sf: St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)), hu: U(ctx, i, names, over, qs, m, Pair.fst(V.Work, V.Stay, y)), +ew: Wd.World.Is(i, t),
  -G: V.Worked & V.Stay -> Type,
  rec: @w2: V.Work -> @st2: V.Stay -> W.Work.Ok(i, w2) -> Sp.Stay.Part<st2, i> -> St.Stay.Fits(i, st2) -> U(ctx, i, names, over, qs, m, w2) -> Wd.World.Is(i, G.Work.t(w2)) ->
    (@z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, z), i> -> F(ctx, i, names, over, qs, Pair.fst(V.Worked, V.Stay, z)) -> G(z)) ->
    G(V.Work.go(m, w2, i, names, over, qs, again, st2)),
  k: @z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, z), i> -> F(ctx, i, names, over, qs, Pair.fst(V.Worked, V.Stay, z)) -> G(z)) ->
  G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))):
  match y g:
    case (+w2, st2) G.Grows{+e, ex, ps, cl, hh, kn}:
      rec(w2, st2, hw, hs, sf, hu, Equal.trans(List<&2, Bk.Term>, V.Tried.world(G.Work.t(w2)), V.Tried.world(t), Wd.Given(i), e, ew),
        z => hz => g2 => hs3 => hf => k(z, hz, G.then(t, G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.Grows{e, ex, ps, cl, hh, kn}, g2), hs3, hf))

# The work of n units from w, for any use G of it: k gets the work with its facts, and F of it
def go_on(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data,
  ~ustep: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> @u: V.Tried -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Ran.Is<Sp.Stay.book(i), j, t, u> -> U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)),
  ~uwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}}) -> U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}),
  ~fidle: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(c, i, names, over, qs, n, V.Work.idle{t}) -> F(c, i, names, over, qs, V.Worked{n, t}),
  ~fwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(c, i, names, over, qs, 0n, V.Work.run{t, r}) -> F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}),
  +ctx: Cx, n: Nat, w: V.Work, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, st: V.Stay, h: W.Work.Ok(i, w),
  hs: Sp.Stay.Part<st, i>, +sf: St.Stay.Fits(i, st), hu: U(ctx, i, names, over, qs, n, w), +ew: Wd.World.Is(i, G.Work.t(w)), -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> F(ctx, i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.go(n, w, i, names, over, qs, again, st)):
  match n w h hu:
    case n V.Work.idle{+t} h hu:
      k((V.Worked{n, t}, st), h, G.same(t), hs, fidle(ctx, i, names, over, qs, n, t, hu))
    case 0n V.Work.run{+t, +r} Sp.And{h, hr} hu:
      k((V.Worked{0n, V.Tried.wait(t, r)}, st), W.wait(t, r, i, h, hr), G.wait(t, r), hs, fwait(ctx, i, names, over, qs, t, r, hu))
    case 1n++m V.Work.run{+t, +r} Sp.And{h, hr} hu:
      pay_go(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, m, r, t, i, names, over, qs, again, st, h, hr, hs, sf, ew, hu, y => G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))),
        y => hw => g => hs2 => sf2 => hu2 => paid_go(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, m, y, t, i, names, over, qs, again, hw, g, hs2, sf2, hu2, ew, G,
          w2 => st2 => hw2 => hs3 => sf3 => hu3 => ew2 => k2 => go_on(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, m, w2, i, names, over, qs, again, st2, hw2, hs3, sf3, hu3, ew2, G, k2), k))

def all_or(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data,
  ~ustep: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> @u: V.Tried -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Ran.Is<Sp.Stay.book(i), j, t, u> -> U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)),
  ~uwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}}) -> U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}),
  ~fidle: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(c, i, names, over, qs, n, V.Work.idle{t}) -> F(c, i, names, over, qs, V.Worked{n, t}),
  ~fwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(c, i, names, over, qs, 0n, V.Work.run{t, r}) -> F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}),
  +ctx: Cx, m: Nat, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, +h: Sp.Tried.Ok(i, t), +ew: Wd.World.Is(i, t), -r: V.Stay,
  o: St.Or.Is<i, r>, hu: U(ctx, i, names, over, qs, 1n+m, V.Work.of(t, i, names, over, qs, again)), -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> F(ctx, i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.go(1n+m, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, r)):
  match o:
    case St.Or.Is{st, e, hs, sf}:
      +w = V.Work.of(t, i, names, over, qs, again)
      %Equal.sym(V.Stay, r, st, e) : G(V.Work.go(1n+m, w, i, names, over, qs, again, _))
      go_on(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, 1n+m, w, i, names, over, qs, again, st, W.work_of(t, i, names, over, qs, again, h), hs, sf, hu,
        Wd.grows_world(t, G.Work.t(w), i, G.work_of(t, i, names, over, qs, again), ew), G,
        z => hz => g => hs2 => hf => k(z, hz, G.then(t, G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.work_of(t, i, names, over, qs, again), g), hs2, hf))

# what holds at the start of the work of n units from t
def Start(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data, +ctx: Cx, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, n: Nat, +t: V.Tried) -> Data:
  match n:
    case 0n:
      F(ctx, i, names, over, qs, V.Worked{0n, t})
    case 1n+m:
      U(ctx, i, names, over, qs, 1n+m, V.Work.of(t, i, names, over, qs, again))

# The work, with the core that stays, for any use G of it: k gets the work with its facts, and F of it
def all_on(~Cx: Data, ~U: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> Nat -> V.Work -> Data, ~F: Cx -> D.Instance -> Ctx.Marks() -> Ctx.Marks() -> Qs() -> V.Worked -> Data,
  ~ustep: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @again: Bool -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> @u: V.Tried -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Ran.Is<Sp.Stay.book(i), j, t, u> -> U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)),
  ~uwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @m: Nat -> @t: V.Tried -> @j: V.Job -> @l: Nat -> U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}}) -> U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}),
  ~fidle: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(c, i, names, over, qs, n, V.Work.idle{t}) -> F(c, i, names, over, qs, V.Worked{n, t}),
  ~fwait: @c: Cx -> @i: D.Instance -> @names: Ctx.Marks() -> @over: Ctx.Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(c, i, names, over, qs, 0n, V.Work.run{t, r}) -> F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}),
  +ctx: Cx, n: Nat, +t: V.Tried, +i: D.Instance, +names: Ctx.Marks(), +over: Ctx.Marks(), +qs: Qs(), +again: Bool, fits: Unit -> Bool, st: V.Stay,
  +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, hu: Start(~Cx, ~U, ~F, ctx, i, names, over, qs, again, n, t),
  -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> F(ctx, i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.all(n, t, i, names, over, qs, again, fits, st)):
  match n hu:
    case 0n hu:
      k((V.Worked{0n, t}, st), h, G.same(t), hs, hu)
    case 1n+m hu:
      Co.with_fits(st, i, hs, G(V.Work.all(1n+m, t, i, names, over, qs, again, fits, st)), hs2 => sf => all_or(~Cx, ~U, ~F, ~ustep, ~uwait, ~fidle, ~fwait, ctx, m, t, i, names, over, qs, again, h, ew, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names(qs, names)),
          St.or_is(fits, st, V.Tried.x(t), z => V.Asks.names(qs, names), i, u => St.fresh_part(V.Tried.x(t), V.Asks.names(qs, names), i, Wd.shelf_for(t, i, h, ew), Equal.trans(Bool, V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), fits(Unit{}), True{}, Equal.sym(Bool, fits(Unit{}), V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))), hf), u)), hs2, hf, sf), hu, G, k))
