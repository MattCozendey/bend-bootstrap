import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_first.bend as Fi
import ../ones.bend as On
import ../rest.bend as Y
import ./solver_inv.bend as Inv
import ./checks_kept.bend as Kk
import ../../../Theory/proofs/run_type_fits.bend as Rf
import ./solver_every.bend as E
import ./ctx.bend as Ctx

# A run that settles a question, or tells more of it
# ==================================================
#
# The work from a state of the question at the step s: before the run that serves the question, it is the next one to be
# paid, with fuel for it (A); after it, the question is settled, or the step is larger (B). The core that stays is
# linear, so this rides the facts of the work (Inv.all_on).

#
# Before the run that pays the price, it is the next one to be paid, with fuel for it (A); after it, what it told stays
# (B). The core that stays is linear, so this rides the facts of the work (Inv.all_on)

# ks: the names of the question q, s: the step that the run starts from
type Ctx is Data:
  Ctx{ks: Ctx.Names(), q: D.Question, s: Nat}

def Phase.A(+ks: Ctx.Names(), +open: Ctx.Names(), +s: Nat, n: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.run{t, V.Run{j, l}}:
      Sp.And<Sp.And<Go.Le(1n, n), Go.Le(l, n)>, Go.Starts<j, t, s, ks, open>>
    case V.Work.idle{_}:
      Empty

def Phase.B(+ks: Ctx.Names(), +open: Ctx.Names(), +over: Nm.Trie<Bool>, +s: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Go.After<ks, open, over, s, t>
    case V.Work.run{t, _}:
      Go.Kept(1n+s, ks, open, t)

def Pay.U(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, n: Nat, w: V.Work) -> Data:
  match c:
    case Ctx{+ks, +q, +s}:
      Sp.And<Sp.And<Sp.And<{qs == [q] : List<&2, D.Question>}, Go.Asks(q, names, ks)>, Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i))))>, Either<&2, &2, Phase.A(ks, Sl.Instance.open(i), s, n, w), Phase.B(ks, Sl.Instance.open(i), over, s, w)>>

def Pay.F(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, y: V.Worked) -> Data:
  match c:
    case Ctx{+ks, _, +s}:
      Go.After<ks, Sl.Instance.open(i), over, s, Go.Worked.t(y)>

def works_b(w: V.Work, -ks: Ctx.Names(), -open: Ctx.Names(), -over: Nm.Trie<Bool>, -s: Nat, h: Go.Works(1n+s, ks, open, w)) -> Phase.B(ks, open, over, s, w):
  match w:
    case V.Work.idle{_}:
      Go.After.more{h}
    case V.Work.run{_, _}:
      h

def Both(+ks: Ctx.Names(), +open: Ctx.Names(), +over: Nm.Trie<Bool>, +s: Nat, m: Nat, w: V.Work) -> Data:
  Either<&2, &2, Phase.A(ks, open, s, m, w), Phase.B(ks, open, over, s, w)>

# the work after a run that told a
def after_u(+u: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +again: Bool, +ks: Ctx.Names(), +ea: Go.Asks(q, names, ks), +s: Nat, -m: Nat, a: Go.After<ks, Sl.Instance.open(i), over, s, u>) ->
  Both(ks, Sl.Instance.open(i), over, s, m, Go.Wo(u, i, names, over, q, again)):
  match a:
    case Go.After.done{+h}:
      %Equal.sym(V.Work, Go.Wo(u, i, names, over, q, again), V.Work.idle{u}, Go.settled_idle(u, i, names, over, q, again, ks, ea, h)) : Both(ks, Sl.Instance.open(i), over, s, m, _)
      Inr{Go.After.done{h}}
    case Go.After.more{h}:
      Inr{works_b(Go.Wo(u, i, names, over, q, again), ks, Sl.Instance.open(i), over, s, Go.of_keep(u, i, names, over, q, again, 1n+s, ks, Sl.Instance.open(i), h))}

def or_not(a: Bool, b: Bool, ha: Kk.Is(a), h: Kk.Is(Bool.or(Bool.not(a), b))) -> Kk.Is(b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff(Kk.Is(False{}), h)
    case False{} _:
      K.ff(Kk.Is(b), ha)

# the job that the core that stays runs again asked for the names of the question, so they are covered
def kept_a(+ds: List<&2, Bk.Def>, j: V.Job, t: V.Tried, +u: V.Tried, +over: Nm.Trie<Bool>, +ks: Ctx.Names(), +open: Ctx.Names(), +s: Nat, hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(ds))), hy: {V.Job.stays(j) == True{} : Bool},
  f: Inv.Kept.Facts<ds, V.Job.again(j, t), t, u>, h: Go.Starts<j, t, s, ks, open>) -> Go.After<ks, open, over, s, u>:
  match j t f h:
    case V.Job{+asked, +p, +old, +step, +ch, +fit} V.Tried{+w, +x, +ps, +os, +fs, +rs, +g} Inv.Kept.Facts{_, _, +bs, _, el, hf, +ek, e} Go.Starts{+hs, +le, +ep, +hk, +hst}:
      +j2 = {V.Job{asked, p, V.Part.known(step, ps, os, p), step, ch, fit} : V.Job}
      +t2 = {V.Tried{w, x, ps, os, fs, rs, g} : V.Tried}
      +ea = Go.names_eq(asked, ks, or_not(V.Job.stays(V.Job{asked, p, old, step, ch, fit}), V.Names.same(asked, ks), hy, hst))
      +hc = {(%Equal.sym(List<&2, Bk.Def>, V.Kept.book(asked, x), D.Defs.keep(ds, asked), ek) : Kk.Cover(ks, _, V.Part.s(V.Part.known(step, ps, os, p)), ps, os);
        Kk.cover_of(ks, ds, asked, step, ps, os, p, hb, (%Equal.sym(Ctx.Names(), asked, ks, ea) : Kk.Is(Th.Names.within(ks, _)); Rf.within_refl(ks)))) : Kk.Cover(ks, V.Kept.book(asked, x), V.Part.s(V.Part.known(step, ps, os, p)), ps, os)}
      %Equal.sym(V.Tried, u, V.Tried.kept.of(V.Kept.book(asked, x), bs, j2, t2), e) : Go.After<ks, open, over, s, _>
      Go.kept_ends(bs, j2, t2, s, ks, open, over, Go.Starts{hs, le, ep, hk, hst}, el, hf, hc)

def ran_a(+ds: List<&2, Bk.Def>, +j: V.Job, +t: V.Tried, +u: V.Tried, +over: Nm.Trie<Bool>, +ks: Ctx.Names(), +open: Ctx.Names(), +s: Nat, hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(ds))), ri: Inv.Ran.Is<ds, j, t, u>, h: Go.Starts<j, t, s, ks, open>) -> Go.After<ks, open, over, s, u>:
  match ri h:
    case Inv.Ran.fresh{e} h:
      %Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.After<ks, open, over, s, _>
      Go.job_ends(j, t, s, ks, open, over, h)
    case Inv.Ran.kept{hy, f} h:
      kept_a(ds, j, t, u, over, ks, open, s, hb, hy, f, h)

def ran_b(-ds: List<&2, Bk.Def>, +j: V.Job, +t: V.Tried, +u: V.Tried, +ks: Ctx.Names(), +open: Ctx.Names(), +s: Nat, h: Go.Kept(1n+s, ks, open, t), ri: Inv.Ran.Is<ds, j, t, u>) -> Go.Kept(1n+s, ks, open, u):
  match ri:
    case Inv.Ran.fresh{e}:
      %Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.Kept(1n+s, ks, open, _)
      Go.run_keep(j, t, 1n+s, ks, open, h)
    case Inv.Ran.kept{_, Inv.Kept.Facts{_, _, +bs, _, _, _, _, e}}:
      +j2 = V.Job.again(j, t)
      +ds2 = V.Kept.book(V.Job.asked(j2), V.Tried.x(t))
      %Equal.sym(V.Tried, u, V.Tried.kept.of(ds2, bs, j2, t), e) : Go.Kept(1n+s, ks, open, _)
      Go.kept_of_keep(ds2, bs, j2, t, 1n+s, ks, open, h)

def pay_ran(+u: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +again: Bool, +ks: Ctx.Names(), +ea: Go.Asks(q, names, ks), +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))), +s: Nat, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  x: Both(ks, Sl.Instance.open(i), over, s, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Both(ks, Sl.Instance.open(i), over, s, m, Go.Wo(u, i, names, over, q, again)):
  match x:
    case Inl{Sp.And{_, h}}:
      after_u(u, i, names, over, q, again, ks, ea, s, m, ran_a(Sp.Stay.book(i), j, t, u, over, ks, Sl.Instance.open(i), s, hb, ri, h))
    case Inr{h}:
      Inr{works_b(Go.Wo(u, i, names, over, q, again), ks, Sl.Instance.open(i), over, s, Go.of_keep(u, i, names, over, q, again, 1n+s, ks, Sl.Instance.open(i), ran_b(Sp.Stay.book(i), j, t, u, ks, Sl.Instance.open(i), s, h, ri)))}

def pay_step(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat, +u: V.Tried,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Pay.U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)):
  match c hu:
    case Ctx{+ks, +q, +s} Sp.And{Sp.And{Sp.And{+eq, +ea}, +hb}, x}:
      Sp.And{Sp.And{Sp.And{eq, ea}, hb}, (%Equal.sym(List<&2, D.Question>, qs, [q], eq) : Both(ks, Sl.Instance.open(i), over, s, m, V.Work.of(u, i, names, over, _, again)); pay_ran(u, i, names, over, q, again, ks, ea, hb, s, m, t, j, l, x, ri))}

def pay_wait(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}})) -> Pay.U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}):
  match c hu:
    case Ctx{+ks, +q, +s} Sp.And{e, Inl{Sp.And{Sp.And{_, +hl}, h}}}:
      Sp.And{e, Inl{Sp.And{Sp.And{K.le.trans(1n, 1n+l, m, K.le.of_zero(l), hl), hl}, h}}}
    case Ctx{+ks, +q, +s} Sp.And{e, Inr{h}}:
      Sp.And{e, Inr{h}}

def pay_idle(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -n: Nat, -t: V.Tried, hu: Pay.U(c, i, names, over, qs, n, V.Work.idle{t})) -> Pay.F(c, i, names, over, qs, V.Worked{n, t}):
  match c hu:
    case Ctx{+ks, _, +s} Sp.And{_, Inl{no}}:
      Empty.absurd(Go.After<ks, Sl.Instance.open(i), over, s, t>, no)
    case Ctx{+ks, _, +s} Sp.And{_, Inr{a}}:
      a

def pay_out(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, +t: V.Tried, r: V.Run, hu: Pay.U(c, i, names, over, qs, 0n, V.Work.run{t, r})) -> Pay.F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}):
  match c r hu:
    case Ctx{+ks, _, +s} V.Run{j, l} Sp.And{_, Inl{Sp.And{Sp.And{h1, _}, _}}}:
      K.ff(Go.After<ks, Sl.Instance.open(i), over, s, V.Tried.wait(t, V.Run{j, l})>, h1)
    case Ctx{+ks, _, +s} V.Run{+j, +l} Sp.And{_, Inr{h}}:
      Go.After.more{Go.wait_keep(t, V.Run{j, l}, 1n+s, ks, Sl.Instance.open(i), h)}

# The stage of a question
# -----------------------

def U(+ks: Ctx.Names(), +q: D.Question, +s: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, n: Nat, w: V.Work) -> Data:
  Pay.U(Ctx{ks, q, s}, i, names, over, [q], n, w)

# the work from t begins as begins says: settled, or the run that serves the question comes next, with fuel for it
def began_u(+m: Nat, w: V.Work, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Ctx.Names(), +ea: Go.Asks(q, names, ks), +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))),
  +s: Nat, +s0: Nat, l0: Go.Le(s, s0), hn: Go.Le(1n, 1n+m), big: Go.Big(1n+m, V.Names.part(ks, V.Tried.x(t))), +hk: Go.Part.held(ks, V.Tried.x(t)),
  -out: Data, fin: out -> Go.Settled(ks, Sl.Instance.open(i), over, t), b: Go.Began<w, t, ks, Sl.Instance.open(i), s0, out>) -> U(ks, q, s, i, names, over, 1n+m, w):
  match b:
    case Go.Began.idle{e, done}:
      %Equal.sym(V.Work, w, V.Work.idle{t}, e) : U(ks, q, s, i, names, over, 1n+m, _)
      Sp.And{Sp.And{Sp.And{{==}, ea}, hb}, Inr{Go.After.done{fin(done)}}}
    case Go.Began.run{+step, +runs, V.Run{+j, +left}, e, +le, Sp.And{Sp.And{Sp.And{+ep, small}, cost}, +sv}}:
      +x = V.Tried.x(t)
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +two = Go.serves_job(j, left, step, ks, c, open, sv)
      +hl = E.And.l(Go.Le(step, Go.Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, two)
      +hs = E.And.r(Go.Le(step, Go.Job.step(j)), {V.Job.serves(j, ks, c, open) == True{} : Bool}, two)
      +ex = Equal.sym(Sh.Shelf, V.Tried.x(Go.Runs(t, runs)), x, Go.runs_x(t, runs))
      %Equal.sym(V.Work, w, V.Work.run{Go.Runs(t, runs), V.Run{j, left}}, e) : U(ks, q, s, i, names, over, 1n+m, _)
      Sp.And{Sp.And{Sp.And{{==}, ea}, hb}, Inl{Sp.And{Sp.And{hn, big(left, small, cost)},
        Go.Starts{
          (%ex : {V.Job.serves(j, ks, V.Names.part(ks, _), open) == True{} : Bool}; hs),
          K.le.trans(s, step, Go.Job.step(j), K.le.trans(s, s0, step, l0, le), hl),
          (%ex : {Go.Job.part(j) == V.Names.part(Go.Job.asked(j), _) : V.Part}; ep),
          (%ex : {Y.Names.in(ks, V.Part.s(V.Names.part(ks, _))) == True{} : Bool}; hk),
          Go.serves_stays(j, left, step, ks, c, open, sv)}}}}

# the stage after the work: k gets the work with the stage that it comes to. The core that stays is looked at once
def stage_inv(+n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Ctx.Names(), +ea: Go.Asks(q, names, ks), hn: Go.Le(1n, n), big: Go.Big(n, V.Names.part(ks, V.Tried.x(t))),
  +hk: Go.Part.held(ks, V.Tried.x(t)), hs: Go.Rests(t), +s: Nat, fits: Unit -> Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hss: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))),
  g: Go.Stage<ks, Sl.Instance.open(i), over, s, t>) -> Go.By(x => Go.Stage<ks, Sl.Instance.open(i), over, 1n+s, x>, V.Work.all(n, t, i, names, over, [q], True{}, fits, st)):
  match n g:
    case 0n Go.Stage.done{+h0}:
      R => k => k((V.Worked{0n, t}, st), Go.Stage.done{h0})
    case 1n++m Go.Stage.done{+h0}:
      R => k => (%Equal.sym(V.Work, Go.Wo(t, i, names, over, q, True{}), V.Work.idle{t}, Go.settled_idle(t, i, names, over, q, True{}, ks, ea, h0)) : R(V.Work.go(1n+m, _, i, names, over, [q], True{}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names))))
        k((V.Worked{1n+m, t}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names))), Go.Stage.done{h0}))
    case 0n Go.Stage.at{_}:
      K.ff(Go.By(x => Go.Stage<ks, Sl.Instance.open(i), over, 1n+s, x>, V.Work.all(0n, t, i, names, over, [q], True{}, fits, st)), hn)
    case 1n++m Go.Stage.at{l0}:
      +open = Sl.Instance.open(i)
      R => k => Inv.all_on(~Ctx, ~c => j => ns => ov => qs => n => w => Pay.U(c, j, ns, ov, qs, n, w), ~c => j => ns => ov => qs => y => Pay.F(c, j, ns, ov, qs, y),
        ~c => j => ns => ov => qs => ag => m => t => r => l => u => hu => ri => pay_step(c, j, ns, ov, qs, ag, m, t, r, l, u, hu, ri),
        ~c => j => ns => ov => qs => m => t => r => l => hu => pay_wait(c, j, ns, ov, qs, m, t, r, l, hu),
        ~c => j => ns => ov => qs => n => t => hu => pay_idle(c, j, ns, ov, qs, n, t, hu),
        ~c => j => ns => ov => qs => t => r => hu => pay_out(c, j, ns, ov, qs, t, r, hu),
        Ctx{ks, q, s}, 1n+m, t, i, names, over, [q], True{}, fits, st, h, hss, hf, ew,
        began_u(m, Go.Wo(t, i, names, over, q, True{}), t, i, names, over, q, ks, ea, hb, s, Go.Step(ks, open, t), l0, hn, big, hk, Go.Settled(ks, open, over, t), d => d, Go.begins(t, i, names, over, q, ks, ea, hs)), R,
        y => ok => gr => hs2 => f => k(y, Go.stage_of(ks, open, over, s, Go.Worked.t(Pair.fst(V.Worked, V.Stay, y)), f)))

def Then(+i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, +ws: List<&2, V.Want>) -> V.Work:
  V.Work.then(Bool.or(V.Wants.any(ws), True{}), ws, u => V.Wants.of([q], names, True{}, x, ps, os, fs, Sl.Instance.open(i), over), i, over, w, x, ps, os, fs, rs, g)

# the first page, from what the first look at the question wants: k gets the work with the stage that it comes to
def first_start(+m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Ctx.Names(), +ea: Go.Asks(q, names, ks), hn: Go.Le(1n, 1n+m),
  +w: List<&2, Bk.Term>, +x: Sh.Shelf, +ps: List<&2, V.Part>, +os: Nm.Trie<On.One>, +fs: List<&2, V.Failed>, +rs: List<&2, V.Run>, +g: Nm.Trie<V.Glance>, big: Go.Big(1n+m, V.Names.part(ks, x)), +hk: Go.Part.held(ks, x), hs: Go.Rests(V.Tried{w, x, ps, os, fs, rs, g}),
  +a: List<&2, V.Want>, +ea2: {V.Wants.of([q], names, False{}, x, ps, os, fs, Sl.Instance.open(i), over) == a : List<&2, V.Want>}, fits: Unit -> Bool, st: V.Stay, +h: Sp.Tried.Ok(i, V.Tried{w, x, ps, os, fs, rs, g}), hss: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {w == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))),
  b: Fi.Start<a, ks, Fi.Out<x, ps, os, fs, ks, Sl.Instance.open(i), over>>) ->
  Go.By(y => Go.Stage<ks, Sl.Instance.open(i), over, 1n, y>, V.Work.all(1n+m, V.Tried{w, x, ps, os, fs, rs, g}, i, names, over, [q], False{}, fits, st)):
  match b:
    case Fi.Start.none{+e, o}:
      +open = Sl.Instance.open(i)
      +t = {V.Tried{w, x, ps, os, fs, rs, g} : V.Tried}
      +ws = V.Wants.of([q], names, False{}, x, ps, os, fs, open, over)
      R => k => (%Equal.sym(List<&2, V.Want>, ws, Nil{}, Equal.trans(List<&2, V.Want>, ws, a, Nil{}, ea2, e)) :
          R(V.Work.go(1n+m, Then(i, names, over, q, w, x, ps, os, fs, rs, g, _), i, names, over, [q], False{}, V.Stay.or(fits, st, x, z => V.Asks.names([q], names))))
        k((V.Worked{1n+m, t}, V.Stay.or(fits, st, x, z => V.Asks.names([q], names))), Fi.out_stage(w, x, ps, os, fs, rs, g, ks, open, over, (%Go.wanted_is(False{}, i, names, over, q, False{}, x, ps, os, fs, ks, ea) : {_ == Nil{} : List<&2, V.Want>}; Equal.trans(List<&2, V.Want>, ws, a, Nil{}, ea2, e)), o)))
    case Fi.Start.one{+step, +e}:
      +open = Sl.Instance.open(i)
      +t = {V.Tried{w, x, ps, os, fs, rs, g} : V.Tried}
      +ws = V.Wants.of([q], names, False{}, x, ps, os, fs, open, over)
      +work = V.Work.want([V.Want{ks, step}], i, over, w, x, ps, os, fs, rs, g)
      +ew2 = Equal.trans(List<&2, V.Want>, ws, a, [V.Want{ks, step}], ea2, e)
      R => k => Inv.all_on(~Ctx, ~c => j => ns => ov => qs => n => w => Pay.U(c, j, ns, ov, qs, n, w), ~c => j => ns => ov => qs => y => Pay.F(c, j, ns, ov, qs, y),
        ~c => j => ns => ov => qs => ag => m => t => r => l => u => hu => ri => pay_step(c, j, ns, ov, qs, ag, m, t, r, l, u, hu, ri),
        ~c => j => ns => ov => qs => m => t => r => l => hu => pay_wait(c, j, ns, ov, qs, m, t, r, l, hu),
        ~c => j => ns => ov => qs => n => t => hu => pay_idle(c, j, ns, ov, qs, n, t, hu),
        ~c => j => ns => ov => qs => t => r => hu => pay_out(c, j, ns, ov, qs, t, r, hu),
        Ctx{ks, q, 0n}, 1n+m, t, i, names, over, [q], False{}, fits, st, h, hss, hf, ew,
        (%Equal.sym(List<&2, V.Want>, ws, [V.Want{ks, step}], ew2) : U(ks, q, 0n, i, names, over, 1n+m, Then(i, names, over, q, w, x, ps, os, fs, rs, g, _));
          began_u(m, work, t, i, names, over, q, ks, ea, hb, 0n, 0n, {==}, hn, big, hk, Empty, no => Empty.absurd(Go.Settled(ks, open, over, t), no),
            Go.want_one(0n, step, i, over, w, x, ps, os, fs, rs, g, ks, Empty, K.le.of_zero(step), hs))), R,
        y => ok => gr => hs2 => f => k(y, Go.stage_of(ks, open, over, 0n, Go.Worked.t(Pair.fst(V.Worked, V.Stay, y)), f)))

# the first page: k gets the work with the stage that it comes to. The core that stays is looked at once
def first_inv(n: Nat, t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Ctx.Names(), +ea: Go.Asks(q, names, ks), hn: Go.Le(1n, n), big: Go.Big(n, V.Names.part(ks, V.Tried.x(t))), +hk: Go.Part.held(ks, V.Tried.x(t)), hs: Go.Rests(t),
  +hm: {Y.Names.meet(ks, over) == False{} : Bool}, fits: Unit -> Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hss: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +hb: Kk.Is(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i))))) ->
  Go.By(y => Go.Stage<ks, Sl.Instance.open(i), over, 1n, y>, V.Work.all(n, t, i, names, over, [q], False{}, fits, st)):
  match n t:
    case 0n _:
      K.ff(Go.By(y => Go.Stage<ks, Sl.Instance.open(i), over, 1n, y>, V.Work.all(0n, t, i, names, over, [q], False{}, fits, st)), hn)
    case 1n++m V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +open = Sl.Instance.open(i)
      +a = Go.Wanted(False{}, x, ps, os, fs, ks, open, over)
      first_start(m, i, names, over, q, ks, ea, hn, w, x, ps, os, fs, rs, g, big, hk, hs, a, Go.wanted_is(False{}, i, names, over, q, False{}, x, ps, os, fs, ks, ea), fits, st, h, hss, hf, ew, hb, Fi.start(x, ps, os, fs, ks, open, over, hm))
