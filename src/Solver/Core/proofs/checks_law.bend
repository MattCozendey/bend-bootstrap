import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/nat.bend as Nn
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../proposal.bend as Pr
import ../search.bend as F
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_answer.bend as An
import ./checks_bare.bend as B
import ./checks_end.bend as En
import ./checks_go.bend as Go
import ./checks_say.bend as Sa
import ./checks_state.bend as St
import ./checks_tell.bend as Tl
import ./checks_turn.bend as Tu
import ./solver_checks.bend as Cs
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Ys
import ./solver_went.bend as Wt
import ./solver_core.bend as Co
import ./solver_laws_st.bend as Lst
import ./solver_adds.bend as Ad
import ../impl.bend as Cr
import ../ones.bend as O
import ../../../Shared/proofs/split.bend as By

# Law.Checks
# ==========
#
# Three pages answer a question that rests on no hole: each one takes it to larger sizes. A page has the fuel for one run
# of the defs that the question rests on, so that no run waits.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# The core that stays
# --------------------

def Copy(st: V.Stay, +i: D.Instance) -> Data:
  Ad.Copy<st, i>

# the core that stays at the start, built from its commands m over the closed part ks
def S0(+m: Maybe<&2, Lst.Cmds()>, +ks: Names(), +i: D.Instance) -> V.Stay:
  Ad.S0(m, ks, i)

def went_ok(-i: D.Instance, -c: V.Compiled, -fuel: U32, -c2: V.Compiled, -fuel2: U32, w: Rw.Went<i, c, fuel, c2, fuel2>) -> Sp.Represents(c2, i):
  match w:
    case Rw.Went{r, _, _}:
      r

def worked_ok(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +mx: U32, +q: D.Question, +again: Bool, st: V.Stay, hs: Sp.Stay.Part<st, i>) -> Sp.Represents(B.Worked(c, mx, [q], again, st), i):
  Co.core_ok(i, c, r, mx, [q], again, st, hs)(y => Sp.Represents(P.Paid.c(Pair.fst(V.Paid, V.Stay, y)), i),
    y => w => _ => went_ok(i, c, mx, P.Paid.c(Pair.fst(V.Paid, V.Stay, y)), P.Paid.fuel(Pair.fst(V.Paid, V.Stay, y)), w))

# the core that stays after the work still has the book
def stays_cp(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +mx: U32, +q: D.Question, +again: Bool, st: V.Stay, hs: Sp.Stay.Part<st, i>) -> Copy(P.Stays(c, mx, [q], again, st), i):
  Co.core_ok(i, c, r, mx, [q], again, st, hs)(y => Copy(Pair.snd(V.Paid, V.Stay, y), i),
    y => _ => hs2 => Ad.copy_of(Pair.snd(V.Paid, V.Stay, y), i, hs2))

# The core that stays after the work does not depend on the glances
# ----------------------------------------------------------------

def Sn(r: V.Worked & V.Stay, i: D.Instance, names: Nm.Trie<Bool>, bad: List<&2, Sl.Hint>, whole: Bool, over: Nm.Trie<Bool>, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32) -> V.Stay:
  Pair.snd(V.Paid, V.Stay, V.Paid.of(r, i, names, bad, whole, over, more, turns, fuel))

def Gsn(m: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, bad: List<&2, Sl.Hint>, whole: Bool, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32, st: V.Stay) -> V.Stay:
  Sn(V.Work.go(m, w, i, names, over, qs, again, st), i, names, bad, whole, over, more, turns, fuel)

def Gsame(m: Nat, i: D.Instance, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, qs: List<&2, D.Question>, again: Bool, bad: List<&2, Sl.Hint>, whole: Bool, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, fuel: U32) -> Type:
  @w: V.Work -> @st: V.Stay -> {Gsn(m, B.Bare.work(w), i, names, over, qs, again, bad, whole, more, turns, fuel, st) == Gsn(m, w, i, names, over, qs, again, bad, whole, more, turns, fuel, st) : V.Stay}

def run_st(+j: V.Job, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32,
  ih: Gsame(m, i, names, over, qs, again, bad, whole, more, turns, fuel)) ->
  {Gsn(m, V.Work.of(V.Tried.run(j, B.bare(t)), i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, st) == Gsn(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, st) : V.Stay}:
  Equal.trans(V.Stay, Gsn(m, V.Work.of(V.Tried.run(j, B.bare(t)), i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, st),
    Gsn(m, B.Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), i, names, over, qs, again, bad, whole, more, turns, fuel, st), Gsn(m, V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, st),
    Equal.cong(V.Work, V.Stay, z => Gsn(m, z, i, names, over, qs, again, bad, whole, more, turns, fuel, st), V.Work.of(V.Tried.run(j, B.bare(t)), i, names, over, qs, again), B.Bare.work(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again)), B.pay_run(j, t, i, names, over, qs, again)),
    ih(V.Work.of(V.Tried.run(j, t), i, names, over, qs, again), st))

def ran_st(stays: Bool, +j: V.Job, t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32,
  ih: Gsame(m, i, names, over, qs, again, bad, whole, more, turns, fuel)) ->
  {Sn(V.Work.paid(V.Work.ran(V.Job.ran(stays, j, B.bare(t), st), i, names, over, qs, again), z => st => V.Work.go(m, z, i, names, over, qs, again, st)), i, names, bad, whole, over, more, turns, fuel)
    == Sn(V.Work.paid(V.Work.ran(V.Job.ran(stays, j, t, st), i, names, over, qs, again), z => st => V.Work.go(m, z, i, names, over, qs, again, st)), i, names, bad, whole, over, more, turns, fuel) : V.Stay}:
  match stays j t st:
    case True{} +j +t V.Stay.kept{c, +at}:
      {\{True: \{V.Job: +asked => +p0 => _ => +step => +choices => +fit => \{V.Tried: +w => +x => +p => +o => +f => +rs => +g => (+j2 = {V.Job{asked, p0, V.Part.known(step, p, o, p0), step, choices, fit} : V.Job}; {\{Tuple: +bs => c2 => (+ds = V.Kept.book(V.Job.asked(j2), x); +h = V.Heard.of(ds, bs, 0n, Nil{}, True{}); +o2 = V.Ones.kept(ds, bs, V.Part.s(V.Job.old(j2)), o); +k = V.Tried.kept.heard(h, j2, V.Tried{w, x, p, o2, f, rs, g}); +e = Equal.trans(V.Work, V.Work.of(V.Tried.kept.heard(h, j2, V.Tried{w, x, p, o2, f, rs, Nm.Trie.empty{}}), i, names, over, qs, again), V.Work.of(B.bare(k), i, names, over, qs, again), B.Bare.work(V.Work.of(k, i, names, over, qs, again)), Equal.cong(V.Tried, V.Work, z2 => V.Work.of(z2, i, names, over, qs, again), V.Tried.kept.heard(h, j2, V.Tried{w, x, p, o2, f, rs, Nm.Trie.empty{}}), B.bare(k), {\{V.Heard: \{Nil: _ => {==}; \{Con: _ => _ => _ => {==}; \{}}}; \{}} : @h2: V.Heard -> {V.Tried.kept.heard(h2, j2, V.Tried{w, x, p, o2, f, rs, Nm.Trie.empty{}}) == B.bare(V.Tried.kept.heard(h2, j2, V.Tried{w, x, p, o2, f, rs, g})) : V.Tried}}(h)), B.of_bare(k, i, names, over, qs, again)); Equal.trans(V.Stay, Gsn(m, V.Work.of(V.Tried.kept.heard(h, j2, V.Tried{w, x, p, o2, f, rs, Nm.Trie.empty{}}), i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, V.Stay.kept{c2, at}), Gsn(m, B.Bare.work(V.Work.of(k, i, names, over, qs, again)), i, names, over, qs, again, bad, whole, more, turns, fuel, V.Stay.kept{c2, at}), Gsn(m, V.Work.of(k, i, names, over, qs, again), i, names, over, qs, again, bad, whole, more, turns, fuel, V.Stay.kept{c2, at}), Equal.cong(V.Work, V.Stay, z2 => Gsn(m, z2, i, names, over, qs, again, bad, whole, more, turns, fuel, V.Stay.kept{c2, at}), V.Work.of(V.Tried.kept.heard(h, j2, V.Tried{w, x, p, o2, f, rs, Nm.Trie.empty{}}), i, names, over, qs, again), B.Bare.work(V.Work.of(k, i, names, over, qs, again)), e), ih(V.Work.of(k, i, names, over, qs, again), V.Stay.kept{c2, at}))); \{}} : @r2: List<&2, Word(8n)> & Cr.Core -> {Sn(V.Work.paid(V.Work.ran(V.Tried.kept(r2, j2, V.Tried{w, x, p, o, f, rs, Nm.Trie.empty{}}, at), i, names, over, qs, again), z3 => st3 => V.Work.go(m, z3, i, names, over, qs, again, st3)), i, names, bad, whole, over, more, turns, fuel) == Sn(V.Work.paid(V.Work.ran(V.Tried.kept(r2, j2, V.Tried{w, x, p, o, f, rs, g}, at), i, names, over, qs, again), z3 => st3 => V.Work.go(m, z3, i, names, over, qs, again, st3)), i, names, bad, whole, over, more, turns, fuel) : V.Stay}}(V.Kept.job(j2, x, at, c))); \{}}; \{}}; \{False: +j3 => +t2 => run_st(j3, t2, V.Stay.kept{c, at}, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih); \{}}} : @held2: Bool -> @+j4: V.Job -> @t3: V.Tried -> {Sn(V.Work.paid(V.Work.ran(V.Job.held(held2, j4, B.bare(t3), c, at), i, names, over, qs, again), z5 => st4 => V.Work.go(m, z5, i, names, over, qs, again, st4)), i, names, bad, whole, over, more, turns, fuel) == Sn(V.Work.paid(V.Work.ran(V.Job.held(held2, j4, t3, c, at), i, names, over, qs, again), z5 => st4 => V.Work.go(m, z5, i, names, over, qs, again, st4)), i, names, bad, whole, over, more, turns, fuel) : V.Stay}}(V.Names.held(V.Job.asked(j), at), j, t)
    case True{} +j +t V.Stay.none{}:
      run_st(j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case False{} +j +t st:
      run_st(j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)

def pay_st(r: V.Run, +t: V.Tried, st: V.Stay, +m: Nat, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32,
  ih: Gsame(m, i, names, over, qs, again, bad, whole, more, turns, fuel)) ->
  {Sn(V.Work.paid(V.Work.pay(r, B.bare(t), i, names, over, qs, again, st), z => st => V.Work.go(m, z, i, names, over, qs, again, st)), i, names, bad, whole, over, more, turns, fuel)
    == Sn(V.Work.paid(V.Work.pay(r, t, i, names, over, qs, again, st), z => st => V.Work.go(m, z, i, names, over, qs, again, st)), i, names, bad, whole, over, more, turns, fuel) : V.Stay}:
  match r:
    case V.Run{+j, 0n}:
      ran_st(V.Job.stays(j), j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case V.Run{+j, 1n+0n}:
      ran_st(V.Job.stays(j), j, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, ih)
    case V.Run{+j, 1n+(1n+left)}:
      ih(V.Work.run{t, V.Run{j, 1n+left}}, st)

def go_st(+n: Nat, w: V.Work, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, st: V.Stay) ->
  {Gsn(n, B.Bare.work(w), i, names, over, qs, again, bad, whole, more, turns, fuel, st) == Gsn(n, w, i, names, over, qs, again, bad, whole, more, turns, fuel, st) : V.Stay}:
  match n w:
    case n V.Work.idle{_}:
      {==}
    case 0n V.Work.run{_, _}:
      {==}
    case 1n+m V.Work.run{+t, +r}:
      pay_st(r, t, st, m, i, names, over, qs, again, bad, whole, more, turns, fuel, w => st => go_st(m, w, i, names, over, qs, again, bad, whole, more, turns, fuel, st))

# The states of the session
# -------------------------

# the states after the pages, and the cores that stay
def A1(c: V.Compiled, +mx: U32, +q: D.Question, +limits: Contract.Limits, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Compiled:
  Tu.Then(c, mx, q, False{}, limits, S0(m, pk, i))

def S1(c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Stay:
  P.Stays(c, mx, [q], False{}, S0(m, pk, i))

def A2(+c: V.Compiled, +mx: U32, +q: D.Question, +limits: Contract.Limits, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Compiled:
  Tu.Then(A1(c, mx, q, limits, m, pk, i), mx, q, True{}, limits, S1(c, mx, q, m, pk, i))

def S2(+c: V.Compiled, +mx: U32, +q: D.Question, +limits: Contract.Limits, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Stay:
  P.Stays(A1(c, mx, q, limits, m, pk, i), mx, [q], True{}, S1(c, mx, q, m, pk, i))

def A3(+c: V.Compiled, +mx: U32, +q: D.Question, +limits: Contract.Limits, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Compiled:
  Tu.Then(A2(c, mx, q, limits, m, pk, i), mx, q, True{}, limits, S2(c, mx, q, limits, m, pk, i))

def S3(+c: V.Compiled, +mx: U32, +q: D.Question, +limits: Contract.Limits, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Stay:
  P.Stays(A2(c, mx, q, limits, m, pk, i), mx, [q], True{}, S2(c, mx, q, limits, m, pk, i))

# the same without the glances: they do not depend on the limits
def D1(+c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Compiled:
  B.Worked(B.Bare(c), mx, [q], False{}, S0(m, pk, i))

def U1(+c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Stay:
  P.Stays(B.Bare(c), mx, [q], False{}, S0(m, pk, i))

def D2(+c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Compiled:
  B.Worked(D1(c, mx, q, m, pk, i), mx, [q], True{}, U1(c, mx, q, m, pk, i))

def U2(+c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Stay:
  P.Stays(D1(c, mx, q, m, pk, i), mx, [q], True{}, U1(c, mx, q, m, pk, i))

def Last(+c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Compiled:
  B.Worked(D2(c, mx, q, m, pk, i), mx, [q], True{}, U2(c, mx, q, m, pk, i))

def U3(+c: V.Compiled, +mx: U32, +q: D.Question, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +i: D.Instance) -> V.Stay:
  P.Stays(D2(c, mx, q, m, pk, i), mx, [q], True{}, U2(c, mx, q, m, pk, i))

# c is a state of the session, with the core that stays s; d and u are the same without the glances
type Now<-i: D.Instance, -c: V.Compiled, -d: V.Compiled, -s: V.Stay, -u: V.Stay> is Data:
  Now{r: Sp.Represents(c, i), e: {B.Bare(c) == d : V.Compiled}, es: {s == u : V.Stay}, cp: Copy(s, i)}

def then_now(+i: D.Instance, +c: V.Compiled, +d: V.Compiled, -s: V.Stay, -u: V.Stay, n: Now<i, c, d, s, u>, +mx: U32, +q: D.Question, +again: Bool, +limits: Contract.Limits) ->
  Now<i, Tu.Then(c, mx, q, again, limits, s), B.Worked(d, mx, [q], again, u), P.Stays(c, mx, [q], again, s), P.Stays(d, mx, [q], again, u)>:
  match n:
    case Now{+r, +e, +es, Ad.Copy{+pk, +closed, Lst.Copy{+m, +em, +read}, +f0}}:
      +fi = {(%em : Sp.Stay.Fits(i, _); f0) : Sp.Stay.Fits(i, Ad.S0(m, pk, i))}
      +eu : {S0(m, pk, i) == u : V.Stay} = Equal.trans(V.Stay, S0(m, pk, i), s, u, Equal.sym(V.Stay, s, S0(m, pk, i), em), es)
      %eu : Now<i, Tu.Then(c, mx, q, again, limits, s), B.Worked(d, mx, [q], again, _), P.Stays(c, mx, [q], again, s), P.Stays(d, mx, [q], again, _)>
      %Equal.sym(V.Stay, s, S0(m, pk, i), em) : Now<i, Tu.Then(c, mx, q, again, limits, _), B.Worked(d, mx, [q], again, S0(m, pk, i)), P.Stays(c, mx, [q], again, _), P.Stays(d, mx, [q], again, S0(m, pk, i))>
      %e : Now<i, Tu.Then(c, mx, q, again, limits, S0(m, pk, i)), B.Worked(_, mx, [q], again, S0(m, pk, i)), P.Stays(c, mx, [q], again, S0(m, pk, i)), P.Stays(_, mx, [q], again, S0(m, pk, i))>
      +w = B.Worked(c, mx, [q], again, S0(m, pk, i))
      +rw = worked_ok(i, c, r, mx, q, again, S0(m, pk, i), Ad.ok_at(m, pk, i, closed, read, fi))
      Now{went_ok(i, w, mx, P.Seen(w, [q], limits), mx, Wt.look_ok(i, w, rw, mx, P.Limits.m(limits), [q])),
        Equal.trans(V.Compiled, B.Bare(P.Seen(w, [q], limits)), B.Bare(w), B.Worked(B.Bare(c), mx, [q], again, S0(m, pk, i)), B.look_bare(w, P.Limits.m(limits), [q]), Equal.sym(V.Compiled, B.Worked(B.Bare(c), mx, [q], again, S0(m, pk, i)), B.Bare(w), B.work_bare(c, mx, [q], again, S0(m, pk, i)))),
        Equal.sym(V.Stay, P.Stays(B.Bare(c), mx, [q], again, S0(m, pk, i)), P.Stays(c, mx, [q], again, S0(m, pk, i)), {\{V.Compiled: +i2 => +names => +bad => +whole => +over => +t => +more => +turns => {\{Zero: _ => {==}; \{Succ: m2 => \{V.Tried: +w2 => +x => +p => +o => +f => +rs => +g => (+u2 = {V.Tried{w2, x, p, o, f, rs, g} : V.Tried}; s2 = V.Stay.or(z => V.Instance.fits(i2, names, bad), S0(m, pk, i), x, z2 => V.Asks.names([q], names)); Equal.trans(V.Stay, Gsn(1n+m2, V.Work.of(B.bare(u2), i2, names, over, [q], again), i2, names, over, [q], again, bad, whole, more, turns, mx, s2), Gsn(1n+m2, B.Bare.work(V.Work.of(u2, i2, names, over, [q], again)), i2, names, over, [q], again, bad, whole, more, turns, mx, s2), Gsn(1n+m2, V.Work.of(u2, i2, names, over, [q], again), i2, names, over, [q], again, bad, whole, more, turns, mx, s2), Equal.cong(V.Work, V.Stay, z2 => Gsn(1n+m2, z2, i2, names, over, [q], again, bad, whole, more, turns, mx, s2), V.Work.of(B.bare(u2), i2, names, over, [q], again), B.Bare.work(V.Work.of(u2, i2, names, over, [q], again)), B.of_bare(u2, i2, names, over, [q], again)), go_st(1n+m2, V.Work.of(u2, i2, names, over, [q], again), i2, names, over, [q], again, bad, whole, more, turns, mx, s2))); \{}}; \{}}} : @n2: Nat -> @t2: V.Tried -> {Sn(V.Work.all(n2, B.bare(t2), i2, names, over, [q], again, z => V.Instance.fits(i2, names, bad), S0(m, pk, i)), i2, names, bad, whole, over, more, turns, mx) == Sn(V.Work.all(n2, t2, i2, names, over, [q], again, z => V.Instance.fits(i2, names, bad), S0(m, pk, i)), i2, names, bad, whole, over, more, turns, mx) : V.Stay}}(U32.to_nat(mx), t); \{}} : @c2: V.Compiled -> {P.Stays(B.Bare(c2), mx, [q], again, S0(m, pk, i)) == P.Stays(c2, mx, [q], again, S0(m, pk, i)) : V.Stay}}(c)),
        stays_cp(i, c, r, mx, q, again, S0(m, pk, i), Ad.ok_at(m, pk, i, closed, read, fi))}

def now_first(-i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(i, pk), read: Lst.Reads(m, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(m, pk, i))) -> Now<i, c, B.Bare(c), S0(m, pk, i), S0(m, pk, i)>:
  Now{r, {==}, {==}, Ad.Copy{pk, closed, Lst.Copy{m, {==}, read}, fi}}

def last_now(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(i, pk), read: Lst.Reads(m, Ad.Part(i, pk)), +fi: Sp.Stay.Fits(i, Ad.S0(m, pk, i)), +mx: U32, +q: D.Question, +limits: Contract.Limits) ->
  Now<i, A3(c, mx, q, limits, m, pk, i), Last(c, mx, q, m, pk, i), S3(c, mx, q, limits, m, pk, i), U3(c, mx, q, m, pk, i)>:
  +n1 = then_now(i, c, B.Bare(c), S0(m, pk, i), S0(m, pk, i), now_first(i, c, r, m, pk, closed, read, fi), mx, q, False{}, limits)
  +n2 = then_now(i, A1(c, mx, q, limits, m, pk, i), D1(c, mx, q, m, pk, i), S1(c, mx, q, m, pk, i), U1(c, mx, q, m, pk, i), n1, mx, q, True{}, limits)
  then_now(i, A2(c, mx, q, limits, m, pk, i), D2(c, mx, q, m, pk, i), S2(c, mx, q, limits, m, pk, i), U2(c, mx, q, m, pk, i), n2, mx, q, True{}, limits)

def now_ok(-i: D.Instance, -c: V.Compiled, -d: V.Compiled, -s: V.Stay, -u: V.Stay, n: Now<i, c, d, s, u>) -> Sp.Represents(c, i):
  match n:
    case Now{r, _, _, _}:
      r

def now_cp(-i: D.Instance, -c: V.Compiled, -d: V.Compiled, -s: V.Stay, -u: V.Stay, n: Now<i, c, d, s, u>) -> Copy(s, i):
  match n:
    case Now{_, _, _, cp}:
      cp

def the_at(m: Nat, -q: D.Question, -c: V.Compiled, -room: Bool, h: {Nat.is_eq(m, 0n) == False{} : Bool}) -> {V.Says.at(V.Says.of(m, [q], c, room), 0n, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}:
  match m:
    case 0n:
      K.ft({V.Says.at(V.Says.of(0n, [q], c, room), 0n, 0n) == Some{V.Say.of(c, q, room)} : Maybe<&2, V.Say>}, h)
    case 1n+0n:
      {==}
    case 1n+(1n+_):
      {==}

def Solver(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Solver():
  Sp.solver(~X, ~make, ~edit, ~propose, ~steps)

# one page more
def page_say(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, -c: V.Compiled, -held: P.Held(X), -q: D.Question, -again: Bool, -fuel: U32, -limits: Contract.Limits, -st: V.Stay, -n: Nat, -Q: V.Page -> Type, -done: U32,
  +e: {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again, st), fuel, limits)
    == Contract.Solved{P.The(Tu.Then(c, fuel, q, again, limits, st), [q], 0n, limits), Tu.Open(X, Tu.Then(c, fuel, q, again, limits, st), held, q, True{}, P.Stays(c, fuel, [q], again, st)), done, True{}} : P.Solved(X)},
  a: Either<Q(P.The(Tu.Then(c, fuel, q, again, limits, st), [q], 0n, limits)), Sl.Pages.Say(n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, Tu.Then(c, fuel, q, again, limits, st), held, q, True{}, P.Stays(c, fuel, [q], again, st)), fuel, limits, Q)>) ->
  Sl.Pages.Say(1n+n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, again, st), fuel, limits, Q):
  %Equal.sym(P.Solved(X), F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again, st), fuel, limits),
    Contract.Solved{P.The(Tu.Then(c, fuel, q, again, limits, st), [q], 0n, limits), Tu.Open(X, Tu.Then(c, fuel, q, again, limits, st), held, q, True{}, P.Stays(c, fuel, [q], again, st)), done, True{}}, e) :
    Sl.Solved.Say(Solver(~X, ~make, ~edit, ~propose, ~steps), _, Q, next => Sl.Pages.Say(n, Solver(~X, ~make, ~edit, ~propose, ~steps), next, fuel, limits, Q))
  a

# what the page of a state is, when the question asks for its names
def turn(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +again: Bool, +mx: U32, +limits: Contract.Limits, -st: V.Stay, +cp: Copy(st, D.Instance{book, open}), +hm: {D.Questions.drop(P.Limits.m(limits), [q]) == Nil{} : List<&2, D.Question>}) ->
  {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again, st), mx, limits)
    == Contract.Solved{P.The(Tu.Then(c, mx, q, again, limits, st), [q], 0n, limits), Tu.Open(X, Tu.Then(c, mx, q, again, limits, st), held, q, True{}, P.Stays(c, mx, [q], again, st)), P.Paid.fuel(P.Ran(c, mx, [q], again, st)), True{}} : P.Solved(X)}:
  match cp:
    case Ad.Copy{+pk, +closed, Lst.Copy{+m, +em, +read}, +f0}:
      +fi = {(%em : Sp.Stay.Fits(D.Instance{book, open}, _); f0) : Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open}))}
      +i = {D.Instance{book, open} : D.Instance}
      %Equal.sym(V.Stay, st, S0(m, pk, i), em) : {F.Solver.page(~X, ~make, ~edit, ~propose, ~steps, Tu.Open(X, c, held, q, again, _), mx, limits)
        == Contract.Solved{P.The(Tu.Then(c, mx, q, again, limits, _), [q], 0n, limits), Tu.Open(X, Tu.Then(c, mx, q, again, limits, _), held, q, True{}, P.Stays(c, mx, [q], again, _)), P.Paid.fuel(P.Ran(c, mx, [q], again, _)), True{}} : P.Solved(X)}
      Tu.page(~X, ~make, ~edit, ~propose, ~steps, c, held, sh, q, again, mx, limits, S0(m, pk, i), hm, Cs.Question.names(q),
        St.plain(book, open, q, ks, kw, B.Worked(c, mx, [q], again, S0(m, pk, i)), worked_ok(i, c, r, mx, q, again, S0(m, pk, i), Ad.ok_at(m, pk, i, closed, read, fi))))

# what holds of the third page comes out in three pages
def three(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +mx: U32, +limits: Contract.Limits, +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), -Q: V.Page -> Type, a: Q(P.The(A3(c, mx, q, limits, m, pk, D.Instance{book, open}), [q], 0n, limits))) ->
  Sl.Pages.Say(3n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, False{}, S0(m, pk, D.Instance{book, open})), mx, limits, Q):
  +i = {D.Instance{book, open} : D.Instance}
  +hm = Tu.drop_one(P.Limits.m(limits), q, hz)
  +a1 = A1(c, mx, q, limits, m, pk, i)
  +a2 = A2(c, mx, q, limits, m, pk, i)
  +n1 = then_now(i, c, B.Bare(c), S0(m, pk, i), S0(m, pk, i), now_first(i, c, r, m, pk, closed, read, fi), mx, q, False{}, limits)
  +n2 = then_now(i, a1, D1(c, mx, q, m, pk, i), S1(c, mx, q, m, pk, i), U1(c, mx, q, m, pk, i), n1, mx, q, True{}, limits)
  +r1 = now_ok(i, a1, D1(c, mx, q, m, pk, i), S1(c, mx, q, m, pk, i), U1(c, mx, q, m, pk, i), n1)
  +r2 = now_ok(i, a2, D2(c, mx, q, m, pk, i), S2(c, mx, q, limits, m, pk, i), U2(c, mx, q, m, pk, i), n2)
  +c1 = now_cp(i, a1, D1(c, mx, q, m, pk, i), S1(c, mx, q, m, pk, i), U1(c, mx, q, m, pk, i), n1)
  +c2 = now_cp(i, a2, D2(c, mx, q, m, pk, i), S2(c, mx, q, limits, m, pk, i), U2(c, mx, q, m, pk, i), n2)
  page_say(~X, ~make, ~edit, ~propose, ~steps, c, held, q, False{}, mx, limits, S0(m, pk, i), 2n, Q, P.Paid.fuel(P.Ran(c, mx, [q], False{}, S0(m, pk, i))), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, False{}, mx, limits, S0(m, pk, i), Ad.Copy{pk, closed, Lst.Copy{m, {==}, read}, fi}, hm),
    Inr{page_say(~X, ~make, ~edit, ~propose, ~steps, a1, held, q, True{}, mx, limits, S1(c, mx, q, m, pk, i), 1n, Q, P.Paid.fuel(P.Ran(a1, mx, [q], True{}, S1(c, mx, q, m, pk, i))), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, a1, r1, held, sh, q, ks, kw, True{}, mx, limits, S1(c, mx, q, m, pk, i), c1, hm),
      Inr{page_say(~X, ~make, ~edit, ~propose, ~steps, a2, held, q, True{}, mx, limits, S2(c, mx, q, limits, m, pk, i), 0n, Q, P.Paid.fuel(P.Ran(a2, mx, [q], True{}, S2(c, mx, q, limits, m, pk, i))), turn(~X, ~make, ~edit, ~propose, ~steps, book, open, a2, r2, held, sh, q, ks, kw, True{}, mx, limits, S2(c, mx, q, limits, m, pk, i), c2, hm), Inl{a})})})

def found_page(+book: List<&2, Bk.Def>, +open: Names(), +q: D.Question, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(D.Instance{book, open}), ks), +c: V.Compiled, +d: V.Compiled, -s: V.Stay, -u: V.Stay, n: Now<D.Instance{book, open}, c, d, s, u>, +limits: Contract.Limits,
  +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, +h: Sa.Clears(St.Compiled.t(d), ks)) -> Sp.Gives<P.The(c, [q], 0n, limits), 0n, Contract.Verdict.Found{}>:
  match n:
    case Now{+r, +e, _, _}:
      +room = P.Limits.room(limits)
      Sp.Gives{V.Say.of(c, q, room), the_at(P.Limits.m(limits), q, c, room, hz),
        An.found_say(c, D.Instance{book, open}, q, room, ks, ea, r, {\{V.Compiled: _ => _ => _ => _ => _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}}; \{}} : @c2: V.Compiled -> @h2: Sa.Clears(St.Compiled.t(B.Bare(c2)), ks) -> Sa.Clears(St.Compiled.t(c2), ks)}(c, (%Equal.sym(V.Compiled, B.Bare(c), d, e) : Sa.Clears(St.Compiled.t(_), ks); h)))}

# the page is sure, or it has the hint
def Tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: List<&2, Word(8n)>, +b: Word(8n), page: V.Page) -> Type:
  +page = page
  Either<
    Sigma<Contract.Verdict, v => Sigma<Sl.Sure(v), _ => Contract.Solver.Gives(D.domain(), Solver(~X, ~make, ~edit, ~propose, ~steps), page, 0n, v)>>,
    Sl.Hinted(Solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, page, 0n, Sl.Hint.refused{Nil{}, k, b})>

def sure_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: List<&2, Word(8n)>, +b: Word(8n), +page: V.Page, g: Sp.Gives<page, 0n, Contract.Verdict.Found{}>) ->
  Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page):
  Inl{Tuple{Contract.Verdict.Found{}, Tuple{Ys.is_sure(), g}}}

def answer_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +k: List<&2, Word(8n)>, +b: Word(8n), +page: V.Page, +y: V.Say, +e: {V.Page.at(page, 0n) == Some{y} : Maybe<&2, V.Say>}, a: An.Answer(y, Tl.R(k, b))) ->
  Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page):
  match a:
    case Inl{g}:
      sure_page(~X, ~make, ~edit, ~propose, ~steps, k, b, page, Sp.Gives{y, e, g})
    case Inr{l}:
      Inr{Ys.hint_row(~X, ~make, ~edit, ~propose, ~steps, page, 0n, Tl.R(k, b), y, e, l)}

def told_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +q: D.Question, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(D.Instance{book, open}), ks),
  +c: V.Compiled, +d: V.Compiled, -s: V.Stay, -u: V.Stay, +n: Now<D.Instance{book, open}, c, d, s, u>, +limits: Contract.Limits, +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, +k: List<&2, Word(8n)>, +b: Word(8n), h: Either<Sa.Clears(St.Compiled.t(d), ks), Sa.Row(St.Compiled.t(d), open, ks, k, b)>) ->
  Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, P.The(c, [q], 0n, limits)):
  match n h:
    case Now{+r, +e, +es, +cp} Inl{+h}:
      sure_page(~X, ~make, ~edit, ~propose, ~steps, k, b, P.The(c, [q], 0n, limits), found_page(book, open, q, ks, ea, c, d, s, u, n, limits, hz, h))
    case Now{+r, +e, _, _} Inr{h}:
      +room = P.Limits.room(limits)
      answer_page(~X, ~make, ~edit, ~propose, ~steps, k, b, P.The(c, [q], 0n, limits), V.Say.of(c, q, room), the_at(P.Limits.m(limits), q, c, room, hz),
        An.row_say(c, D.Instance{book, open}, q, room, ks, ea, r, k, b, {\{V.Compiled: _ => _ => _ => _ => _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}}; \{}} : @c2: V.Compiled -> @h2: Sa.Row(St.Compiled.t(B.Bare(c2)), open, ks, k, b) -> Sa.Row(St.Compiled.t(c2), open, ks, k, b)}(c, (%Equal.sym(V.Compiled, B.Bare(c), d, e) : Sa.Row(St.Compiled.t(_), open, ks, k, b); h))))

# The law
# -------

def with_page(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +mx: U32, +limits: Contract.Limits, +hz: {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool}, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), -Q: V.Page -> Type, go: @+limits: Contract.Limits -> {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool} -> Q(P.The(A3(c, mx, q, limits, m, pk, D.Instance{book, open}), [q], 0n, limits))) ->
  Sl.Pages.Say(3n, Solver(~X, ~make, ~edit, ~propose, ~steps), Tu.Open(X, c, held, q, False{}, S0(m, pk, D.Instance{book, open})), mx, limits, Q):
  three(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, limits, hz, m, pk, closed, read, fi, Q, go(limits, hz))

# what holds of the last state comes out, for all limits
def soon(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +mx: U32, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), -Q: V.Page -> Type, go: @+limits: Contract.Limits -> {Nat.is_eq(P.Limits.m(limits), 0n) == False{} : Bool} -> Q(P.The(A3(c, mx, q, limits, m, pk, D.Instance{book, open}), [q], 0n, limits))) ->
  Sl.Soon(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held, S0(m, pk, D.Instance{book, open})}, q, mx, Q):
  +limits => ha => with_page(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, limits, {\{Contract.Limits: +a => _ => _ => _ => h2 => By.bool.of(Nat.is_eq(U32.to_nat(a), 0n), b => {b == False{} : Bool}, e => (+z = Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Nn.from.to(a)), Equal.cong(Nat, U32, m2 => U32.from_nat(m2), U32.to_nat(a), 0n, K.eq.nat(U32.to_nat(a), 0n, e))); K.ft({True{} == False{} : Bool}, (%z : {U32.is_zero(_) == False{} : Bool}; h2))), e => {==}); \{}} : @limits2: Contract.Limits -> @h2: Sl.Some.Allowed(Contract.Limits.max_answers_per_page(limits2)) -> {Nat.is_eq(P.Limits.m(limits2), 0n) == False{} : Bool}}(limits, ha), m, pk, closed, read, fi, Q, go)

def Whole(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +i: D.Instance, c: F.Kept<X>, +q: D.Question, +ks: Names(), +fuel: U32) -> Type:
  Sigma<Names(), js => Sigma<Sl.Holds.more(i, ks, js), _ => Sigma<Sl.Sizes, n => Sigma<
    Sl.Sizes.Fit(n, D.Defs.keep(Sl.Instance.book(i), js), ks),
    _ => Sigma<
      Sl.Comes.found(Solver(~X, ~make, ~edit, ~propose, ~steps), c, q, fuel, n, D.Defs.keep(Sl.Instance.book(i), js), ks),
      _ => Sl.Comes.refused(Solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, c, q, fuel, n, D.Defs.keep(Sl.Instance.book(i), js), ks)>>>>>

def row_enough(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), +ea: Go.Asks(q, Sp.Names.marked(D.Instance{book, open}), Cs.Question.names(q)), +mx: U32, +k: List<&2, Word(8n)>, +b: Word(8n), h: Either<Sa.Clears(St.Compiled.t(Last(c, mx, q, m, pk, D.Instance{book, open})), Cs.Question.names(q)), Sa.Row(St.Compiled.t(Last(c, mx, q, m, pk, D.Instance{book, open})), open, Cs.Question.names(q), k, b)>) ->
  Sl.Soon(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held, S0(m, pk, D.Instance{book, open})}, q, mx, page => Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page)):
  soon(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, m, pk, closed, read, fi, page => Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page),
    +limits => hz => (told_page(~X, ~make, ~edit, ~propose, ~steps, book, open, q, Cs.Question.names(q), ea, A3(c, mx, q, limits, m, pk, D.Instance{book, open}), Last(c, mx, q, m, pk, D.Instance{book, open}), S3(c, mx, q, limits, m, pk, D.Instance{book, open}), U3(c, mx, q, m, pk, D.Instance{book, open}), last_now(D.Instance{book, open}, c, r, m, pk, closed, read, fi, mx, q, limits), limits, hz, k, b, h)))

def clears_out(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), +ea: Go.Asks(q, Sp.Names.marked(D.Instance{book, open}), Cs.Question.names(q)), +mx: U32, +h: Sa.Clears(St.Compiled.t(Last(c, mx, q, m, pk, D.Instance{book, open})), Cs.Question.names(q))) ->
  Sl.Soon(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held, S0(m, pk, D.Instance{book, open})}, q, mx, page => Contract.Solver.Gives(D.domain(), Solver(~X, ~make, ~edit, ~propose, ~steps), page, 0n, Contract.Verdict.Found{})):
  soon(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, mx, m, pk, closed, read, fi, page => Contract.Solver.Gives(D.domain(), Solver(~X, ~make, ~edit, ~propose, ~steps), page, 0n, Contract.Verdict.Found{}),
    +limits => hz => (found_page(book, open, q, Cs.Question.names(q), ea, A3(c, mx, q, limits, m, pk, D.Instance{book, open}), Last(c, mx, q, m, pk, D.Instance{book, open}), S3(c, mx, q, limits, m, pk, D.Instance{book, open}), U3(c, mx, q, m, pk, D.Instance{book, open}), last_now(D.Instance{book, open}, c, r, m, pk, closed, read, fi, mx, q, limits), limits, hz, h)))

def row_out(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), +ea: Go.Asks(q, Sp.Names.marked(D.Instance{book, open}), Cs.Question.names(q)), +mx: U32, j: Nat, +k: List<&2, Word(8n)>, +b: Word(8n), hk: {Th.Names.has(ks, k) == True{} : Bool}, +n: Sl.Sizes, +ds: List<&2, Bk.Def>, at: Sl.Def.at(ds, j, k), hl: {Sl.Letter(n, ds, j) == Some{b} : Maybe<&2, Word(8n)>}, hb: {Sl.Letter.refuses(Sd.Byte.to_u32(b)) == True{} : Bool},
  h: Sa.Refused(St.Compiled.t(Last(c, mx, q, m, pk, D.Instance{book, open})), open, Cs.Question.names(q), ks, n, ds)) -> Sl.Soon(Solver(~X, ~make, ~edit, ~propose, ~steps), F.Kept{c, held, S0(m, pk, D.Instance{book, open})}, q, mx, page => Tells(~X, ~make, ~edit, ~propose, ~steps, k, b, page)):
  row_enough(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, m, pk, closed, read, fi, ea, mx, k, b, h(j, k, b, hk, at, hl, hb))

def told_all(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), -held: P.Held(X), +sh: Tu.Shape<X, held>, +q: D.Question, +ks: Names(),
  +kw: St.Known<book, open, q, ks>, +m: Maybe<&2, Lst.Cmds()>, +pk: Names(), +closed: Ad.Closed(D.Instance{book, open}, pk), +read: Lst.Reads(m, Ad.Part(D.Instance{book, open}, pk)), +fi: Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open})), +ea: Go.Asks(q, Sp.Names.marked(D.Instance{book, open}), Cs.Question.names(q)), +mx: U32, a: Sa.Tells(book, open, St.Compiled.t(Last(c, mx, q, m, pk, D.Instance{book, open})), Cs.Question.names(q), ks)) ->
  Whole(~X, ~make, ~edit, ~propose, ~steps, D.Instance{book, open}, F.Kept{c, held, S0(m, pk, D.Instance{book, open})}, q, ks, mx):
  match a:
    case Tuple{+js, Tuple{more, Tuple{+n, Tuple{fit, Tuple{found, refused}}}}}:
      +i = {D.Instance{book, open} : D.Instance}
      +qs = Cs.Question.names(q)
      +d = Last(c, mx, q, m, pk, D.Instance{book, open})
      Tuple{js, Tuple{more, Tuple{n, Tuple{fit, Tuple{
        l => clears_out(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, m, pk, closed, read, fi, ea, mx, found(l)),
        j => +k => +b => hk => at => hl => hb => row_out(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, sh, q, ks, kw, m, pk, closed, read, fi, ea, mx, j, k, b, hk, n, D.Defs.keep(book, js), at, hl, hb, refused)}}}}}

# with the core that stays built again from its commands
def kept_whole(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +book: List<&2, Bk.Def>, +open: Names(), +c: V.Compiled, +r: Sp.Represents(c, D.Instance{book, open}), held: P.Held(X), -st: V.Stay, +q: D.Question, +ks: Names(), +kw: St.Known<book, open, q, ks>,
  +hq: {Sl.Question.within(q, ks) == True{} : Bool}, +kn: {Cs.Asked.known(q, Sl.Defs.names(book)) == True{} : Bool}, +fuel: U32, +pay: St.Pays<fuel, book, ks>, least: Sa.Least(book, open, q, ks), cp: Copy(st, D.Instance{book, open})) ->
  Whole(~X, ~make, ~edit, ~propose, ~steps, D.Instance{book, open}, F.Kept{c, held, st}, q, ks, fuel):
  match cp:
    case Ad.Copy{+pk, +closed, Lst.Copy{+m, +e, +read}, +f0}:
      +fi = {(%e : Sp.Stay.Fits(D.Instance{book, open}, _); f0) : Sp.Stay.Fits(D.Instance{book, open}, Ad.S0(m, pk, D.Instance{book, open}))}
      +i = {D.Instance{book, open} : D.Instance}
      %Equal.sym(V.Stay, st, S0(m, pk, i), e) : Whole(~X, ~make, ~edit, ~propose, ~steps, i, F.Kept{c, held, _}, q, ks, fuel)
      told_all(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, Tu.shape(X, held), q, ks, kw, m, pk, closed, read, fi, En.asks(q, ks, Sl.Defs.names(book), hq, kn), fuel,
        (+i3 = {D.Instance{book, open} : D.Instance}; +b0 = B.Bare(c); +r0 = {\{V.Compiled: _ => _ => _ => _ => _ => \{V.Tried: _ => _ => _ => _ => _ => _ => _ => _ => _ => \{Sp.Compiled.Of: ei => en => eb => eg => ew => eo => \{Sp.Tried.Of: a => b => d => e2 => f => g => _ => ts => us => Sp.Compiled.Of{ei, en, eb, eg, ew, eo, Sp.Tried.Of{a, b, d, e2, f, g, Unit{}}, ts, us}; \{}}; \{}}; \{}}; \{}} : @c3: V.Compiled -> @r3: Sp.Represents(c3, i3) -> Sp.Represents(B.Bare(c3), i3)}(c, r); +d1 = D1(c, fuel, q, m, pk, i3); +r1 = worked_ok(i3, b0, r0, fuel, q, False{}, S0(m, pk, i3), Ad.ok_at(m, pk, i3, closed, read, fi)); +c1 = stays_cp(i3, b0, r0, fuel, q, False{}, S0(m, pk, i3), Ad.ok_at(m, pk, i3, closed, read, fi)); +d2 = D2(c, fuel, q, m, pk, i3); +r2 = worked_ok(i3, d1, r1, fuel, q, True{}, U1(c, fuel, q, m, pk, i3), Ad.ok_of(U1(c, fuel, q, m, pk, i3), i3, c1)); +c2 = stays_cp(i3, d1, r1, fuel, q, True{}, U1(c, fuel, q, m, pk, i3), Ad.ok_of(U1(c, fuel, q, m, pk, i3), i3, c1)); +s1 = St.begin(fuel, book, open, q, ks, kw, pay, b0, r0, S0(m, pk, i3), Ad.ok_at(m, pk, i3, closed, read, fi)); +s2 = St.next(fuel, book, open, q, ks, kw, pay, d1, r1, 1n, s1, U1(c, fuel, q, m, pk, i3), Ad.ok_of(U1(c, fuel, q, m, pk, i3), i3, c1)); {\{St.Known: +kn2 => +hq2 => +hc => +ap => \{V.Compiled: _ => _ => _ => _ => _ => +t => _ => _ => \{Sp.Compiled.Of: _ => _ => _ => _ => _ => eo2 => +tt => _ => _ => s3 => (+i2 = {D.Instance{book, open} : D.Instance}; +ks2 = Cs.Question.names(q); En.stage_tells(book, open, V.Tried.world(t), t, St.tried_of(i2, t, tt), q, ks, kn2, hq2, hc, least, ap, St.fails_of(i2, t, tt), (%eo2 : Go.Stage<ks2, open, _, 3n, t>; s3))); \{}}; \{}}; \{}} : @kw2: St.Known<book, open, q, ks> -> @c4: V.Compiled -> @rep2: Sp.Represents(c4, D.Instance{book, open}) -> @s3: St.Stands(Cs.Question.names(q), open, 3n, c4) -> Sa.Tells(book, open, St.Compiled.t(c4), Cs.Question.names(q), ks)}(kw, Last(c, fuel, q, m, pk, i3), worked_ok(i3, d2, r2, fuel, q, True{}, U2(c, fuel, q, m, pk, i3), Ad.ok_of(U2(c, fuel, q, m, pk, i3), i3, c2)), St.next(fuel, book, open, q, ks, kw, pay, d2, r2, 2n, s2, U2(c, fuel, q, m, pk, i3), Ad.ok_of(U2(c, fuel, q, m, pk, i3), i3, c2)))))

def checks(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, i: D.Instance, c: F.Kept<X>, rep: Sp.Kept.Represents(X, c, i), +q: D.Question, +ks: Names(), part: Sl.Part(i, q, ks), +fuel: U32,
  pays: Sl.Pays(fuel, List.length(&2, Bk.Def, D.Defs.keep(Sl.Instance.book(i), ks)))) -> Whole(~X, ~make, ~edit, ~propose, ~steps, i, c, q, ks, fuel):
  match i c rep part:
    case D.Instance{+book, +open} F.Kept{+c, held, st} Tuple{+r, hs} Tuple{kn, Tuple{Tuple{+hq, +hc}, Tuple{least, +ap}}}:
      +i = {D.Instance{book, open} : D.Instance}
      +kn2 = {\{D.Question: _ => _ => h2 => h2; \{}} : @q2: D.Question -> @h2: Sl.Question.Known(i, q2) -> {Cs.Asked.known(q2, Sl.Defs.names(Sl.Instance.book(i))) == True{} : Bool}}(q, kn)
      +kw = {St.Known{kn2, hq, hc, ap} : St.Known<book, open, q, ks>}
      +pay = St.pays_of(fuel, book, ks, pays)
      kept_whole(~X, ~make, ~edit, ~propose, ~steps, book, open, c, r, held, st, q, ks, kw, hq, kn2, fuel, pay, least, Ad.copy_of(st, i, hs))

# Law.Checks of the solver of any proposer
def law_checks(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Checks(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows):
  i => c => rep => q => ks => part => fuel => pays => checks(~X, ~make, ~edit, ~propose, ~steps, i, c, rep, q, ks, part, fuel, pays)
