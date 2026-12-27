import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_grow.bend as G
import ./solver_work.bend as W
import ./solver_stay.bend as St
import ./solver_worked.bend as Wd
import ../../../Compiler/shared/wasm/num.bend as N

# The work with the core that stays, and one more fact of it
# ==========================================================
#
# As Wd.all_by, and k also gets F of the work. U holds of each state that the work comes to: a world that the work
# made (uof), or a run that waits (urun). F holds of what is left when the fuel is out (f0) or when nothing more is
# asked (fidle). The core that stays is linear, so a fact of the work rides this one look at it.

def Qs() -> Data:
  List<&2, D.Question>

def Marks() -> Data:
  Nm.Trie<Bool>

def work_ran(~U: D.Instance -> Marks() -> Marks() -> Qs() -> V.Work -> Data, ~uof: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  y: V.Tried & V.Stay, +t: V.Tried, +i: D.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool,
  ht: Sp.Tried.Ok(i, Pair.fst(V.Tried, V.Stay, y)), g: G.Grows<t, Pair.fst(V.Tried, V.Stay, y)>, hs: Sp.Stay.Ok(Pair.snd(V.Tried, V.Stay, y), Sp.Stay.book(i)), sf: St.Stay.Fits(i, Pair.snd(V.Tried, V.Stay, y)), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Work, V.Stay, y), Sp.Stay.book(i)) -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> U(i, names, over, qs, Pair.fst(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.ran(y, i, names, over, qs, again)):
  match y:
    case (+u, st):
      k((V.Work.of(u, i, names, over, qs, again), st), W.work_of(u, i, names, over, qs, again, ht), G.then(t, u, G.Work.t(V.Work.of(u, i, names, over, qs, again)), g, G.work_of(u, i, names, over, qs, again)), hs, sf, uof(i, names, over, qs, again, u))

# one more unit is paid
def pay_with(~U: D.Instance -> Marks() -> Marks() -> Qs() -> V.Work -> Data, ~uof: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  r: V.Run, +t: V.Tried, +i: D.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r),
  hs: Sp.Stay.Ok(st, Sp.Stay.book(i)), +sf: St.Stay.Fits(i, st), +ew: Wd.World.Is(i, t), -G: V.Work & V.Stay -> Type,
  k: @y: V.Work & V.Stay -> W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)) -> G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Work, V.Stay, y), Sp.Stay.book(i)) -> St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)) -> U(i, names, over, qs, Pair.fst(V.Work, V.Stay, y)) -> G(y)) ->
  G(V.Work.pay(r, t, i, names, over, qs, again, st)):
  match r hr:
    case V.Run{+j, 1n+(1n++left)} Sp.And{hj, fits}:
      k((V.Work.run{t, V.Run{j, 1n+left}}, st), Sp.And{h, Sp.And{hj, N.fits.pred(32n, 1n+left, fits)}}, G.same(t), hs, sf, urun(i, names, over, qs, t, V.Run{j, 1n+left}))
    case V.Run{+j, 1n} Sp.And{hj, _}:
      Wd.ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => work_ran(~U, ~uof, y, t, i, names, over, qs, again, ht, g, hs2, sf2, G, k))
    case V.Run{+j, 0n} Sp.And{hj, _}:
      Wd.ran_by(V.Job.stays(j), j, t, i, st, {==}, hj, h, hs, sf, ew, y => G(V.Work.ran(y, i, names, over, qs, again)), y => ht => g => hs2 => sf2 => work_ran(~U, ~uof, y, t, i, names, over, qs, again, ht, g, hs2, sf2, G, k))

def paid_with(~U: D.Instance -> Marks() -> Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Marks() -> Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  m: Nat, y: V.Work & V.Stay, +t: V.Tried, +i: D.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool,
  hw: W.Work.Ok(i, Pair.fst(V.Work, V.Stay, y)), g: G.Grows<t, G.Work.t(Pair.fst(V.Work, V.Stay, y))>, hs: Sp.Stay.Ok(Pair.snd(V.Work, V.Stay, y), Sp.Stay.book(i)), sf: St.Stay.Fits(i, Pair.snd(V.Work, V.Stay, y)), hu: U(i, names, over, qs, Pair.fst(V.Work, V.Stay, y)), +ew: Wd.World.Is(i, t),
  -G: V.Worked & V.Stay -> Type,
  rec: @w2: V.Work -> @st2: V.Stay -> W.Work.Ok(i, w2) -> Sp.Stay.Ok(st2, Sp.Stay.book(i)) -> St.Stay.Fits(i, st2) -> U(i, names, over, qs, w2) -> Wd.World.Is(i, G.Work.t(w2)) ->
    (@z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, z), Sp.Stay.book(i)) -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, z)) -> G(z)) ->
    G(V.Work.go(m, w2, i, names, over, qs, again, st2)),
  k: @z: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, z)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, z))> -> Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, z), Sp.Stay.book(i)) -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, z)) -> G(z)) ->
  G(V.Work.paid(y, w => st => V.Work.go(m, w, i, names, over, qs, again, st))):
  match y g:
    case (+w2, st2) G.Grows{+e, ex, ps, cl, hh, kn}:
      rec(w2, st2, hw, hs, sf, hu, Equal.trans(List<&2, Bk.Term>, V.Tried.world(G.Work.t(w2)), V.Tried.world(t), Wd.Given(i), e, ew),
        z => hz => g2 => hs3 => hf => k(z, hz, G.then(t, G.Work.t(w2), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.Grows{e, ex, ps, cl, hh, kn}, g2), hs3, hf))

def go_with(~U: D.Instance -> Marks() -> Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Marks() -> Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  n: Nat, w: V.Work, +i: D.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, st: V.Stay, h: W.Work.Ok(i, w),
  hs: Sp.Stay.Ok(st, Sp.Stay.book(i)), +sf: St.Stay.Fits(i, st), hu: U(i, names, over, qs, w), +ew: Wd.World.Is(i, G.Work.t(w)), -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, y), Sp.Stay.book(i)) -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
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

def all_go(~U: D.Instance -> Marks() -> Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Marks() -> Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  n: Nat, +t: V.Tried, +i: D.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, +h: Sp.Tried.Ok(i, t), +ew: Wd.World.Is(i, t), -r: V.Stay,
  o: St.Or.Is<i, Sp.Stay.book(i), r>, -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, y), Sp.Stay.book(i)) -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.go(n, V.Work.of(t, i, names, over, qs, again), i, names, over, qs, again, r)):
  match o:
    case St.Or.Is{st, e, hs, sf}:
      +w = V.Work.of(t, i, names, over, qs, again)
      %Equal.sym(V.Stay, r, st, e) : G(V.Work.go(n, w, i, names, over, qs, again, _))
      go_with(~U, ~F, ~uof, ~urun, ~f0, ~fidle, n, w, i, names, over, qs, again, st, W.work_of(t, i, names, over, qs, again, h), hs, sf, uof(i, names, over, qs, again, t),
        Wd.grows_world(t, G.Work.t(w), i, G.work_of(t, i, names, over, qs, again), ew), G,
        z => hz => g => hs2 => hf => k(z, hz, G.then(t, G.Work.t(w), G.Worked.t(Pair.fst(V.Worked, V.Stay, z)), G.work_of(t, i, names, over, qs, again), g), hs2, hf))

# The work, with the core that stays, for any use G of it: k gets the work with its facts, and F of it
def all_with(~U: D.Instance -> Marks() -> Marks() -> Qs() -> V.Work -> Data, ~F: D.Instance -> Marks() -> Marks() -> Qs() -> V.Worked -> Data, ~uof: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @again: Bool -> @u: V.Tried -> U(i, names, over, qs, V.Work.of(u, i, names, over, qs, again)),
  ~urun: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> @r: V.Run -> U(i, names, over, qs, V.Work.run{t, r}),
  ~f0: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @t: V.Tried -> F(i, names, over, qs, V.Worked{0n, t}),
  ~fidle: @i: D.Instance -> @names: Marks() -> @over: Marks() -> @qs: Qs() -> @n: Nat -> @t: V.Tried -> U(i, names, over, qs, V.Work.idle{t}) -> F(i, names, over, qs, V.Worked{n, t}),
  n: Nat, +t: V.Tried, +i: D.Instance, +names: Marks(), +over: Marks(), +qs: Qs(), +again: Bool, +fits: Bool, st: V.Stay,
  +h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Ok(st, Sp.Stay.book(i)),
  +hf: {fits == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>},
  -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, y), Sp.Stay.book(i)) -> F(i, names, over, qs, Pair.fst(V.Worked, V.Stay, y)) -> G(y)) ->
  G(V.Work.all(n, t, i, names, over, qs, again, fits, st)):
  match n:
    case 0n:
      k((V.Worked{0n, t}, st), h, G.same(t), hs, f0(i, names, over, qs, t))
    case 1n+m:
      all_go(~U, ~F, ~uof, ~urun, ~f0, ~fidle, 1n+m, t, i, names, over, qs, again, h, ew, V.Stay.or(fits, st, V.Tried.x(t)),
        St.or_is(fits, st, V.Tried.x(t), Sp.Stay.book(i), i, u => Wd.shelf_book(t, i, h, ew), hs, hf), G, k)
