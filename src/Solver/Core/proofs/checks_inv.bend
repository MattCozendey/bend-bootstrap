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
import ./solver_grow.bend as Ssolver
import ../../../Shared/proofs/split.bend as Spl
import ./terms.bend as Te

# A run that settles a question, or tells more of it
# ==================================================
#
# The work from a state of the question at the step s: before the run that serves the question, it is the next one to be
# paid, with fuel for it (A); after it, the question is settled, or the step is larger (B). The core that stays is
# linear, so this rides the facts of the work (Inv.all_on).

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

#
# Before the run that pays the price, it is the next one to be paid, with fuel for it (A); after it, what it told stays
# (B). The core that stays is linear, so this rides the facts of the work (Inv.all_on)

# ks: the names of the question q, s: the step that the run starts from
type Ctx is Data:
  Ctx{ks: Names(), q: D.Question, s: Nat}

def Phase.A(+ks: Names(), +open: Names(), +s: Nat, n: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.run{t, V.Run{j, l}}:
      Sp.And<Sp.And<Go.Le(1n, n), Go.Le(l, n)>, Go.Starts<j, t, s, ks, open>>
    case V.Work.idle{_}:
      Empty

def Phase.B(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +s: Nat, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Go.After<ks, open, over, s, t>
    case V.Work.run{t, _}:
      Go.Kept(1n+s, ks, open, t)

def Pay.U(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, n: Nat, w: V.Work) -> Data:
  match c:
    case Ctx{+ks, +q, +s}:
      Sp.And<Sp.And<Sp.And<{qs == [q] : List<&2, D.Question>}, Go.Asks(q, names, ks)>, K.Yes(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i))))>, Either<&2, &2, Phase.A(ks, Sl.Instance.open(i), s, n, w), Phase.B(ks, Sl.Instance.open(i), over, s, w)>>

def Pay.F(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, y: V.Worked) -> Data:
  match c:
    case Ctx{+ks, _, +s}:
      Go.After<ks, Sl.Instance.open(i), over, s, Go.Worked.t(y)>

def works_b(w: V.Work, -ks: Names(), -open: Names(), -over: Nm.Trie<Bool>, -s: Nat, h: Go.Works(1n+s, ks, open, w)) -> Phase.B(ks, open, over, s, w):
  match w:
    case V.Work.idle{_}:
      Go.After.more{h}
    case V.Work.run{_, _}:
      h

def Both(+ks: Names(), +open: Names(), +over: Nm.Trie<Bool>, +s: Nat, m: Nat, w: V.Work) -> Data:
  Either<&2, &2, Phase.A(ks, open, s, m, w), Phase.B(ks, open, over, s, w)>

def pay_step(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat, +u: V.Tried,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, l}}), ri: Inv.Ran.Is<Sp.Stay.book(i), j, t, u>) -> Pay.U(c, i, names, over, qs, m, V.Work.of(u, i, names, over, qs, again)):
  match c hu:
    case Ctx{+ks, +q, +s} Sp.And{Sp.And{Sp.And{+eq, +ea}, +hb}, x}:
      +t6 = Sp.Stay.book(i)
      +t4 = Go.Wo(u, i, names, over, q, again)
      +t1 = Sl.Instance.open(i)
      Sp.And{Sp.And{Sp.And{eq, ea}, hb}, (%Equal.sym(List<&2, D.Question>, qs, [q], eq) : Both(ks, t1, over, s, m, V.Work.of(u, i, names, over, _, again)); {\{Inl: \{Sp.And: _ => h => {\{Go.After.done: +h2 => (%Equal.sym(V.Work, t4, V.Work.idle{u}, Go.settled_idle(u, i, names, over, q, again, ks, ea, h2)) : Both(ks, t1, over, s, m, _); Inr{Go.After.done{h2}}); \{Go.After.more: h2 => Inr{works_b(t4, ks, t1, over, s, Go.of_keep(u, i, names, over, q, again, 1n+s, ks, t1, h2))}; \{}}} : @a2: Go.After<ks, t1, over, s, u> -> Both(ks, t1, over, s, m, t4)}({\{Inv.Ran.fresh: e => h3 => (%Equal.sym(V.Tried, u, V.Tried.run(j, t), e) : Go.After<ks, t1, over, s, _>; Go.job_ends(j, t, s, ks, t1, over, h3)); \{Inv.Ran.kept: hy => f => h3 => {\{V.Job: +asked => +p => old => +step => +ch => +fit => \{V.Tried: w => +x2 => +ps => +os => fs => rs => g => hy2 => (-t7 = V.Kept.book(asked, x2); (+t5 = V.Part.known(step, ps, os, p); \{Inv.Kept.Facts: _ => _ => +bs => _ => el => hf => ek => e2 => \{Go.Starts: hs => le => ep => hk => +hst => (+j2 = {V.Job{asked, p, t5, step, ch, fit} : V.Job}; +t2 = {V.Tried{w, x2, ps, os, fs, rs, g} : V.Tried}; +ea2 = Ssolver.same_eq(asked, ks, K.or_no(V.Job.stays(V.Job{asked, p, old, step, ch, fit}), V.Names.same(asked, ks), hst, hy2)); +hc = {(%Equal.sym(List<&2, Bk.Def>, t7, D.Defs.keep(t6, asked), ek) : Kk.Cover(ks, _, V.Part.s(t5), ps, os); Kk.cover_of(ks, t6, asked, step, ps, os, p, hb, (%Equal.sym(Names(), asked, ks, ea2) : K.Yes(Th.Names.within(ks, _)); Rf.within_refl(ks)))) : Kk.Cover(ks, t7, V.Part.s(t5), ps, os)}; %Equal.sym(V.Tried, u, V.Tried.kept.of(t7, bs, j2, t2), e2) : Go.After<ks, t1, over, s, _>; Go.kept_ends(bs, j2, t2, s, ks, t1, over, Go.Starts{hs, le, ep, hk, hst}, el, hf, hc)); \{}}; \{}})); \{}}; \{}} : @j3: V.Job -> @t3: V.Tried -> @hy2: K.Yes(V.Job.stays(j3)) -> @f2: Inv.Kept.Facts<t6, V.Job.again(j3, t3), t3, u> -> @h22: Go.Starts<j3, t3, s, ks, t1> -> Go.After<ks, t1, over, s, u>}(j, t, hy, f, h3); \{}}} : @ri2: Inv.Ran.Is<t6, j, t, u> -> @h4: Go.Starts<j, t, s, ks, t1> -> Go.After<ks, t1, over, s, u>}(ri, h)); \{}}; \{Inr: h => Inr{works_b(t4, ks, t1, over, s, Go.of_keep(u, i, names, over, q, again, 1n+s, ks, t1, {\{Inv.Ran.fresh: e3 => (%Equal.sym(V.Tried, u, V.Tried.run(j, t), e3) : Go.Kept(1n+s, ks, t1, _); Go.run_keep(j, t, 1n+s, ks, t1, h)); \{Inv.Ran.kept: _ => \{Inv.Kept.Facts: _ => _ => +bs2 => _ => _ => _ => _ => e3 => (+j22 = V.Job.again(j, t); +ds2 = V.Kept.book(V.Job.asked(j22), V.Tried.x(t)); %Equal.sym(V.Tried, u, V.Tried.kept.of(ds2, bs2, j22, t), e3) : Go.Kept(1n+s, ks, t1, _); Go.kept_of_keep(ds2, bs2, j22, t, 1n+s, ks, t1, h)); \{}}; \{}}} : @ri3: Inv.Ran.Is<t6, j, t, u> -> Go.Kept(1n+s, ks, t1, u)}(ri)))}; \{}}} : @x3: Both(ks, t1, over, s, 1n+m, V.Work.run{t, V.Run{j, l}}) -> Both(ks, t1, over, s, m, t4)}(x))}

def pay_wait(c: Ctx, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +m: Nat, +t: V.Tried, +j: V.Job, +l: Nat,
  hu: Pay.U(c, i, names, over, qs, 1n+m, V.Work.run{t, V.Run{j, 1n+(1n+l)}})) -> Pay.U(c, i, names, over, qs, m, V.Work.run{t, V.Run{j, 1n+l}}):
  match c hu:
    case Ctx{_, _, _} Sp.And{e, Inl{Sp.And{Sp.And{_, +hl}, h}}}:
      Sp.And{e, Inl{Sp.And{Sp.And{K.le.trans(1n, 1n+l, m, K.le.of_zero(l), hl), hl}, h}}}
    case Ctx{_, _, _} Sp.And{_, Inr{_}}:
      hu

def pay_idle(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, -n: Nat, -t: V.Tried, hu: Pay.U(c, i, names, over, qs, n, V.Work.idle{t})) -> Pay.F(c, i, names, over, qs, V.Worked{n, t}):
  match c hu:
    case Ctx{+ks, _, +s} Sp.And{_, Inl{no}}:
      Empty.absurd(Go.After<ks, Sl.Instance.open(i), over, s, t>, no)
    case Ctx{_, _, _} Sp.And{_, Inr{a}}:
      a

def pay_out(c: Ctx, +i: D.Instance, -names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, -qs: List<&2, D.Question>, +t: V.Tried, r: V.Run, hu: Pay.U(c, i, names, over, qs, 0n, V.Work.run{t, r})) -> Pay.F(c, i, names, over, qs, V.Worked{0n, V.Tried.wait(t, r)}):
  match c r hu:
    case Ctx{+ks, _, +s} V.Run{_, _} Sp.And{_, Inl{Sp.And{Sp.And{h1, _}, _}}}:
      K.ff(Go.After<ks, Sl.Instance.open(i), over, s, V.Tried.wait(t, r)>, h1)
    case Ctx{+ks, _, +s} V.Run{+j, +l} Sp.And{_, Inr{h}}:
      Go.After.more{Go.wait_keep(t, r, 1n+s, ks, Sl.Instance.open(i), h)}

# The stage of a question
# -----------------------

def U(+ks: Names(), +q: D.Question, +s: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, n: Nat, w: V.Work) -> Data:
  Pay.U(Ctx{ks, q, s}, i, names, over, [q], n, w)

# the work from t begins as begins says: settled, or the run that serves the question comes next, with fuel for it
def began_u(+m: Nat, w: V.Work, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), +hb: K.Yes(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))),
  +s: Nat, +s0: Nat, l0: Go.Le(s, s0), hn: Go.Le(1n, 1n+m), big: Go.Big(1n+m, Te.part.x(ks, t)), +hk: Go.Part.held(ks, V.Tried.x(t)),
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
      +hl = E.And.l(Go.Le(step, Go.Job.step(j)), K.Yes(V.Job.serves(j, ks, c, open)), two)
      +hs = E.And.r(Go.Le(step, Go.Job.step(j)), K.Yes(V.Job.serves(j, ks, c, open)), two)
      +ex = Equal.sym(Sh.Shelf, V.Tried.x(Go.Runs(t, runs)), x, Go.runs_x(t, runs))
      %Equal.sym(V.Work, w, V.Work.run{Go.Runs(t, runs), V.Run{j, left}}, e) : U(ks, q, s, i, names, over, 1n+m, _)
      Sp.And{Sp.And{Sp.And{{==}, ea}, hb}, Inl{Sp.And{Sp.And{hn, big(left, small, cost)},
        Go.Starts{
          (%ex : K.Yes(V.Job.serves(j, ks, V.Names.part(ks, _), open)); hs),
          K.le.trans(s, step, Go.Job.step(j), K.le.trans(s, s0, step, l0, le), hl),
          (%ex : {Go.Job.part(j) == V.Names.part(Go.Job.asked(j), _) : V.Part}; ep),
          (%ex : K.Yes(Y.Names.in(ks, V.Part.s(V.Names.part(ks, _)))); hk),
          Go.serves_stays(j, left, step, ks, c, open, sv)}}}}

# the stage after the work: k gets the work with the stage that it comes to. The core that stays is looked at once
def stage_inv(+n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), hn: Go.Le(1n, n), big: Go.Big(n, Te.part.x(ks, t)),
  +hk: Go.Part.held(ks, V.Tried.x(t)), hs: Go.Rests(t), +s: Nat, fits: Unit -> Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hss: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}, +hb: K.Yes(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i)))),
  g: Go.Stage<ks, Sl.Instance.open(i), over, s, t>) -> Go.By(x => Go.Stage<ks, Sl.Instance.open(i), over, 1n+s, x>, V.Work.all(n, t, i, names, over, [q], True{}, fits, st)):
  match n g:
    case 0n Go.Stage.done{+h0}:
      R => k => k((V.Worked{0n, t}, st), g)
    case 1n++m Go.Stage.done{+h0}:
      R => k => (%Equal.sym(V.Work, Go.Wo(t, i, names, over, q, True{}), V.Work.idle{t}, Go.settled_idle(t, i, names, over, q, True{}, ks, ea, h0)) : R(V.Work.go(1n+m, _, i, names, over, [q], True{}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names))))
        k((V.Worked{1n+m, t}, V.Stay.or(fits, st, V.Tried.x(t), z => V.Asks.names([q], names))), g))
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

# the first page: k gets the work with the stage that it comes to. The core that stays is looked at once
def first_inv(n: Nat, t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +q: D.Question, +ks: Names(), +ea: Go.Asks(q, names, ks), hn: Go.Le(1n, n), big: Go.Big(n, Te.part.x(ks, t)), +hk: Go.Part.held(ks, V.Tried.x(t)), hs: Go.Rests(t),
  +hm: K.No(Y.Names.meet(ks, over)), fits: Unit -> Bool, st: V.Stay, +h: Sp.Tried.Ok(i, t), hss: Sp.Stay.Part<st, i>,
  +hf: {fits(Unit{}) == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  +ew: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}, +hb: K.Yes(Th.Names.within(ks, Sl.Defs.names(Sp.Stay.book(i))))) ->
  Go.By(y => Go.Stage<ks, Sl.Instance.open(i), over, 1n, y>, V.Work.all(n, t, i, names, over, [q], False{}, fits, st)):
  match n t:
    case 0n _:
      K.ff(Go.By(y => Go.Stage<ks, Sl.Instance.open(i), over, 1n, y>, V.Work.all(0n, t, i, names, over, [q], False{}, fits, st)), hn)
    case 1n++m V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +t10 = Te.clear.part(fs, ks, x)
      +t9: V.Tried = V.Tried{w, x, ps, os, fs, rs, g}
      +t8 = Y.Names.meet(ks, over)
      +t7 = V.Known.all(ks, ps, os)
      +t6 = Sl.Instance.open(i)
      +t5 = V.Names.part(ks, x)
      +t4 = V.Fails.enough(False{}, fs, ks, False{})
      +t3 = V.Fails.near(fs, ks)
      +t1 = Go.wanted_is(False{}, i, names, over, q, False{}, x, ps, os, fs, ks, ea)
      +open = t6
      +a = Go.Wanted(False{}, x, ps, os, fs, ks, open, over)
      {\{Fi.Start.none: +e => o => (+open2 = t6; +t2 = {t9 : V.Tried}; +ws = V.Wants.of([q], names, False{}, x, ps, os, fs, open2, over); R => k => (%Equal.sym(List<&2, V.Want>, ws, Nil{}, (%e : {ws == _ : List<&2, V.Want>}; t1)) : R(V.Work.go(1n+m, Then(i, names, over, q, w, x, ps, os, fs, rs, g, _), i, names, over, [q], False{}, V.Stay.or(fits, st, x, z => V.Asks.names([q], names)))) k((V.Worked{1n+m, t2}, V.Stay.or(fits, st, x, z => V.Asks.names([q], names))), Fi.out_stage(w, x, ps, os, fs, rs, g, ks, open2, over, (%t1 : {_ == Nil{} : List<&2, V.Want>}; (%e : {ws == _ : List<&2, V.Want>}; t1)), o)))); \{Fi.Start.one: +step => e => (+open2 = t6; +t2 = {t9 : V.Tried}; +ws = V.Wants.of([q], names, False{}, x, ps, os, fs, open2, over); +work = V.Work.want([V.Want{ks, step}], i, over, w, x, ps, os, fs, rs, g); +ew2 = Equal.trans(List<&2, V.Want>, ws, a, [V.Want{ks, step}], t1, e); R => k => Inv.all_on(~Ctx, ~c => j => ns => ov => qs => n2 => w2 => Pay.U(c, j, ns, ov, qs, n2, w2), ~c => j => ns => ov => qs => y2 => Pay.F(c, j, ns, ov, qs, y2), ~c => j => ns => ov => qs => ag => m2 => t2 => r => l => u => hu => ri => pay_step(c, j, ns, ov, qs, ag, m2, t2, r, l, u, hu, ri), ~c => j => ns => ov => qs => m2 => t2 => r => l => hu => pay_wait(c, j, ns, ov, qs, m2, t2, r, l, hu), ~c => j => ns => ov => qs => n2 => t2 => hu => pay_idle(c, j, ns, ov, qs, n2, t2, hu), ~c => j => ns => ov => qs => t2 => r => hu => pay_out(c, j, ns, ov, qs, t2, r, hu), Ctx{ks, q, 0n}, 1n+m, t2, i, names, over, [q], False{}, fits, st, h, hss, hf, ew, (%Equal.sym(List<&2, V.Want>, ws, [V.Want{ks, step}], ew2) : U(ks, q, 0n, i, names, over, 1n+m, Then(i, names, over, q, w, x, ps, os, fs, rs, g, _)); began_u(m, work, t2, i, names, over, q, ks, ea, hb, 0n, 0n, {==}, hn, big, hk, Empty, no => Empty.absurd(Go.Settled(ks, open2, over, t2), no), Go.want_one(0n, step, i, over, w, x, ps, os, fs, rs, g, ks, Empty, K.le.of_zero(step), hs))), R, y2 => ok => gr => hs2 => f => k(y2, Go.stage_of(ks, open2, over, 0n, Go.Worked.t(Pair.fst(V.Worked, V.Stay, y2)), f)))); \{}}} : @b2: Fi.Start<a, ks, Fi.Out<x, ps, os, fs, ks, t6, over>> -> Go.By(y3 => Go.Stage<ks, t6, over, 1n, y3>, V.Work.all(1n+m, t9, i, names, over, [q], False{}, fits, st))}({\{True: _ => _ => ep2 => ee2 => en2 => Fi.Start.none{{==}, Fi.Out.all{(%Equal.sym(Bool, t7, True{}, ep2) : {V.Want.look(_, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}; {==})}}; \{False: \{True: _ => ep2 => +ee2 => en2 => (%Equal.sym(Bool, t8, False{}, hm) : Fi.Start<V.Want.read(V.Fails.enough(False{}, fs, ks, _), t3, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; %Equal.sym(Bool, t4, True{}, ee2) : Fi.Start<V.Want.read(_, t3, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; Fi.Start.none{{==}, Fi.Out.some{Fi.enough_step(fs, ks, t5, open, ee2)}}); \{False: \{False: ep2 => ee2 => en2 => (%Equal.sym(Bool, t8, False{}, hm) : Fi.Start<V.Want.read(V.Fails.enough(False{}, fs, ks, _), t3, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; %Equal.sym(Bool, t4, False{}, ee2) : Fi.Start<V.Want.read(_, t3, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; %Equal.sym(Bool, t3, False{}, en2) : Fi.Start<V.Want.read(False{}, _, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; Fi.Start.one{0n, {==}}); \{True: ep2 => ee2 => +en2 => (%Equal.sym(Bool, t8, False{}, hm) : Fi.Start<V.Want.read(V.Fails.enough(False{}, fs, ks, _), t3, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; %Equal.sym(Bool, t4, False{}, ee2) : Fi.Start<V.Want.read(_, t3, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; %Equal.sym(Bool, t3, True{}, en2) : Fi.Start<V.Want.read(False{}, _, False{}, x, fs, ks, open, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>; {\{True: _ => ec2 => et2 => Fi.Start.none{{==}, Fi.Out.all{(%Equal.sym(Bool, t7, False{}, ep2) : {V.Want.look(_, True{}, x, fs, ks, open, over, Nil{}) == Nil{} : List<&2, V.Want>}; Spl.bool(V.Fails.enough(True{}, fs, ks, t8), more => {V.Want.read(more, t3, True{}, x, fs, ks, open, Nil{}) == Nil{} : List<&2, V.Want>}, {==}, (%Equal.sym(Bool, t3, True{}, en2) : {V.Want.read(False{}, _, True{}, x, fs, ks, open, Nil{}) == Nil{} : List<&2, V.Want>}; %Equal.sym(Bool, t10, True{}, ec2) : {V.Want.if(Bool.or(_, V.Fails.are_done(True{}, fs, ks, t5, open)), ks, V.Fails.step(fs, ks, t5, open), Nil{}) == Nil{} : List<&2, V.Want>}; {==})))}}; \{False: \{True: ec2 => et2 => Fi.Start.none{{==}, Fi.Out.some{Fi.told_step(fs, ks, t5, open, et2)}}; \{False: ec2 => et2 => Fi.Start.one{V.Fails.step(fs, ks, t5, open), {==}}; \{}}}; \{}}} : @clear2: Bool -> @told2: Bool -> @ec2: {t10 == clear2 : Bool} -> @et2: {V.Fails.told(fs, ks, t5, open) == told2 : Bool} -> Fi.Start<V.Want.if(Bool.or(clear2, told2), ks, V.Fails.step(fs, ks, t5, open), Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>}(t10, V.Fails.told(fs, ks, t5, open), {==}, {==})); \{}}}; \{}}}; \{}}} : @proven2: Bool -> @enough2: Bool -> @near2: Bool -> @+ep2: {t7 == proven2 : Bool} -> @+ee2: {t4 == enough2 : Bool} -> @+en2: {t3 == near2 : Bool} -> Fi.Start<V.Want.look(proven2, False{}, x, fs, ks, open, over, Nil{}), ks, Fi.Out<x, ps, os, fs, ks, open, over>>}(t7, t4, t3, {==}, {==}, {==}))
