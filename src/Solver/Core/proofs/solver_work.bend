import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ../rest.bend as Y
import ../ones.bend as O
import ../small.bend as Q
import ./run_clear.bend as Rc
import ./solver_index.bend as Ix
import ./solver_jobs.bend as J
import ./solver_out.bend as Ou
import ./solver_part.bend as Pt
import ./solver_run.bend as R
import ./solver_small.bend as Sm
import ./small_book.bend as Sb
import ./solver_stay.bend as St
import ../../../Shared/proofs/split.bend as By
import ./solver_reach.bend as Sol
import ./terms.bend as Te

# All work keeps what the compiled instance holds
# ===============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

def out(ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.out(ps, p), P):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Sp.And{a, +b}:
      By.bool(V.Part.is_less(x, p), less => Sp.Every(V.Part, V.Parts.out.if(less, x, V.Parts.out(rest, p)), P), out(rest, p, P, b), Sp.And{a, out(rest, p, P, b)})

def add(+ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, a: P(p), h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.add(p, ps), P):
  Sp.And{a, out(ps, p, P, h)}

# The names that rest on nothing refused are some of the names
# ------------------------------------------------------------

def Free.in(x: Y.Free, +all: Names()) -> Data:
  match x:
    case Y.Free{free, _, _}:
      Ou.In(free, all)

def free_pass(ks: Names(), +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +x: Y.Free, +all: Names(), +hk: Ou.In(ks, all), h: Free.in(x, all)) -> Free.in(Y.Free.pass(ks, refs, x), all):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +b = Y.Free.hit(x, k, Y.Refs.list(Nm.Trie.get(Names(), k, refs)))
      free_pass(rest, refs, Y.Free.if(b, k, x), all, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), hk), {\{True: \{Y.Free: _ => _ => _ => h2 => h2; \{}}; \{False: \{Y.Free: free => _ => _ => h2 => K.and.i(Th.Names.has(all, k), Th.Names.within(free, all), K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), hk), h2); \{}}; \{}}} : @hit2: Bool -> @x2: Y.Free -> @h2: Free.in(x2, all) -> Free.in(Y.Free.if(hit2, k, x2), all)}(b, x, h))

def free_close(n: Nat, x: Y.Free, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +all: Names(), h: Free.in(x, all)) -> Ou.In(Y.Free.close(n, x, refs), all):
  match n x:
    case 1n+m Y.Free{+free, +s, True{}}:
      free_close(m, Y.Free.pass(free, refs, Y.Free{Nil{}, s, False{}}), refs, all, free_pass(free, refs, Y.Free{Nil{}, s, False{}}, all, h, {==}))
    case 1n+m Y.Free{_, _, False{}}:
      h
    case 0n Y.Free{_, _, _}:
      h

# What the core said of a part
# ----------------------------

type Ran<-i: D.Instance, -world: World(), -x: Sh.Shelf, -p: V.Part, -y: V.Heard> is Data:
  Ran{
    old: Names(), mp: Sp.Part.Marked(p), xs: Sp.KnownsIn(D.Instance.fill(i, world), old, 0n, D.Instance.fill(i, world)),
    hc: Rc.Rests(D.Instance.fill(i, world), Sp.Part.ks(p), D.Defs.keep(D.Instance.fill(i, world), Sp.Part.ks(p))),
    ho: R.Heard.Ok(D.Defs.keep(D.Instance.fill(i, world), Sp.Part.ks(p)), V.Marks.of(old), y)}

def ran(+j: V.Job, +i: D.Instance, +world: World(), +x: Sh.Shelf, +y: V.Heard, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, hj: Sp.Job.Ok(i, world, x, j), eh: {V.Job.heard(j, x) == y : V.Heard}) -> Ran<i, world, x, V.Job.p(j), y>:
  match j hj:
    case V.Job{+asked, +p, +old, +step, +choices, +fit} Sp.And{ej, Sp.And{Sp.And{mo, _}, Sp.And{_, xs}}}:
      +ds = D.Instance.fill(i, world)
      +ep : {V.Names.part(asked, x) == p : V.Part} = Equal.cong(V.Job, V.Part, j => V.Job.p(j), Sp.Job.over(asked, old, step, i, x), V.Job{asked, p, old, step, choices, fit}, Equal.sym(V.Job, V.Job{asked, p, old, step, choices, fit}, Sp.Job.over(asked, old, step, i, x), ej))
      Ran{
        Sp.Part.ks(old), (%ep : Sp.Part.Marked(_); Pt.marked(x, ds, ex, asked)), xs,
        (%ep : Rc.Rests(ds, Sp.Part.ks(_), D.Defs.keep(ds, Sp.Part.ks(_))); Pt.closed(x, ds, ex, asked)),
        Rc.job_heard(asked, p, old, step, choices, fit, ds, x, y, (%ep : {V.Part.book(_, x) == D.Defs.keep(ds, Sp.Part.ks(_)) : Defs()}; Pt.book_is(x, ds, ex, asked)), mo, eh)}

# a part of the ones that are not refused
def fine_ok(ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +i: D.Instance, +world: World(), +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +p: V.Part, +hp: Ou.In(ks, Sp.Part.ks(p)), r: Ran<i, world, x, p, V.Heard{why, sure}>,
  +h: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p))) -> Sp.Every(V.Part, V.Parts.fine(ks, sure, why, x, parts), p => Sp.Part.Ok(i, world, p)):
  match ks r:
    case Nil{} _:
      h
    case Con{+k, +rest} Ran{+old, _, xs, _, ho}:
      +t1 = D.Instance.fill(i, world)
      +cs : Names() = ks
      +b = V.Whys.meet(why, V.Marks.of(cs))
      +c = Y.Index.is_closed(Sh.Shelf.x(x), cs, V.Marks.of(cs))
      By.bool(Bool.and(sure, Bool.and(Bool.not(b), c)), b2 => @a: (K.Yes(b2) -> Sp.Part.Ok(i, world, V.Part.of(cs))) -> Sp.Every(V.Part, V.Parts.put(b2, V.Part.of(cs), parts), p => Sp.Part.Ok(i, world, p)), a => add(parts, V.Part.of(cs), p => Sp.Part.Ok(i, world, p), a({==}), h), a => h)(e => Sp.And{{==}, {\{True: +h2 => \{R.Heard.Of: _ => ec => Rc.facts_piece(t1, Sp.Part.ks(p), cs, hp, Ix.kept(t1, cs, Ix.all_of(cs, x, t1, ex, cs, (%{\{Y.Index: _ => _ => {==}; \{}} : @x2: Y.Index -> {Y.Index.is_closed(x2, cs, V.Marks.of(cs)) == Y.Index.closed(cs, V.Marks.of(cs), Sol.Ix.refs(x2)) : Bool}}(Sh.Shelf.x(x)) : K.Yes(_); K.and.r(Bool.not(b), c, h2)))), Rc.facts(t1, t1, Sp.Part.ks(p), old, 0n, why, cs, Pa.drop_zero(t1), hp, K.not_has(b, K.and.l(Bool.not(b), c, h2)), xs, ec)); \{}}; \{False: h2 => _ => K.ff(Sp.Piece<cs, Te.keep.fill(i, world, cs)>, h2); \{}}} : @sure2: Bool -> @+h2: K.Yes(Bool.and(sure2, Bool.and(Bool.not(b), c))) -> @ho2: R.Heard.Ok(D.Defs.keep(t1, Sp.Part.ks(p)), V.Marks.of(old), V.Heard{why, sure2}) -> Sp.Piece<cs, Te.keep.fill(i, world, cs)>}(sure, e, ho)})

def Heard.sure(h: V.Heard) -> Bool:
  match h:
    case V.Heard{_, sure}:
      sure

def fails_add(fs: List<&2, V.Failed>, -f: V.Failed, -P: V.Failed -> Data, e: Sp.Every(V.Failed, fs, P), p: P(f)) -> Sp.Every(V.Failed, V.Fails.add(fs, f), P):
  match fs e:
    case Nil{} _:
      Sp.And{p, Unit{}}
    case Con{_, rest} Sp.And{px, e}:
      Sp.And{px, fails_add(rest, f, P, e, p)}

def Failing(+i: D.Instance, +why: List<&2, V.Why>, +sure: Bool, +j: V.Job, t: V.Tried) -> Data:
  match t:
    case V.Tried{world, +x, parts, ones, fails, runs, _}:
      Sp.Tried.Ok(i, V.Tried{world, x, V.Parts.fine(Te.free.x(x, j, why), sure, why, x, parts), ones, V.Fails.add(fails, V.Failed{j, why, sure}), runs, Nm.Trie.empty{}})

def failing(+i: D.Instance, +why: List<&2, V.Why>, +sure: Bool, +j: V.Job, t: V.Tried, +eh: Sp.Heard.Of<i, V.Tried.world(t), V.Tried.x(t), j, V.Heard{why, sure}>, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Failing(i, why, sure, j, t):
  match t h:
    case V.Tried{+world, +x, +parts, _, +fails, _, _} Sp.Tried.Of{en, +ex, ps, os, fs, rs, _}:
      +t2 = Te.free.x(x, j, why)
      +t1 = V.Part.ks(V.Job.p(j))
      Sp.Tried.Of{
        en, ex, {\{Sp.Heard.fresh: e => fine_ok(t2, sure, why, x, parts, i, world, ex, V.Job.p(j), (%{\{V.Part: _ => _ => {==}; \{}} : @p22: V.Part -> {V.Part.ks(p22) == Sp.Part.ks(p22) : Names()}}(V.Job.p(j)) : Ou.In(t2, _); {\{Y.Index: refs => _ => free_close(List.length(&2, List<&2, Word(8n)>, t1), Y.Free{t1, V.Whys.marks(why), True{}}, refs, t1, Ou.in_self(t1)); \{}} : @x2: Y.Index -> Ou.In(Y.Index.free(x2, t1, V.Whys.marks(why)), t1)}(Sh.Shelf.x(x))), ran(j, i, world, x, V.Heard{why, sure}, ex, hj, e), ps); \{Sp.Heard.kept: bs => _ => _ => e => _ => _ => _ => (+w = Sp.Heard.why(Te.of.book(j, x, bs)); %e : Sp.Every(V.Part, V.Parts.fine(t2, Heard.sure(_), why, x, parts), p => Sp.Part.Ok(i, world, p)); {\{Nil: ps; \{Con: _ => _ => ps; \{}}} : @ks2: Names() -> Sp.Every(V.Part, V.Parts.fine(ks2, False{}, why, x, parts), p3 => Sp.Part.Ok(i, world, p3))}(t2)); \{}}} : @eh2: Sp.Heard.Of<i, world, x, j, V.Heard{why, sure}> -> Sp.Every(V.Part, V.Parts.fine(t2, sure, why, x, parts), p2 => Sp.Part.Ok(i, world, p2))}(eh),
        os, fails_add(fails, V.Failed{j, why, sure}, f => Sp.Failed.Ok(i, world, x, f), fs, Sp.And{hj, eh}), rs, Unit{}}

def heard_ok(y: V.Heard, +j: V.Job, +i: D.Instance, t: V.Tried, +eh: Sp.Heard.Of<i, V.Tried.world(t), V.Tried.x(t), j, y>, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.heard(y, j, t)):
  match y t h:
    case V.Heard{Nil{}, True{}} V.Tried{+world, +x, +parts, _, _, _, _} Sp.Tried.Of{en, +ex, ps, os, fs, rs, gs}:
      -t1 = Sp.Part.Ok(i, world, V.Job.p(j))
      Sp.Tried.Of{en, ex, add(parts, V.Job.p(j), p => Sp.Part.Ok(i, world, p), {\{Sp.Heard.fresh: e => {\{Ran: old => mp => xs => hc => ho => Sp.And{mp, Rc.cleared(D.Instance.fill(i, world), Sp.Part.ks(V.Job.p(j)), old, Nil{}, Sp.Part.ks(V.Job.p(j)), Ou.in_self(Sp.Part.ks(V.Job.p(j))), hc, {==}, xs, ho)}; \{}} : @r2: Ran<i, world, x, V.Job.p(j), V.Heard{Nil{}, True{}}> -> t1}(ran(j, i, world, x, V.Heard{Nil{}, True{}}, ex, hj, e)); \{Sp.Heard.kept: bs => _ => _ => e => _ => _ => _ => (+w2 = Sp.Heard.why(Te.of.book(j, x, bs)); K.ff(t1, (%e : {Heard.sure(V.Heard{w2, False{}}) == Heard.sure(_) : Bool}; {==}))); \{}}} : @eh2: Sp.Heard.Of<i, world, x, j, V.Heard{Nil{}, True{}}> -> t1}(eh), ps), os, fs, rs, gs}
    case V.Heard{Nil{}, False{}} V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      failing(i, Nil{}, False{}, j, t, eh, hj, h)
    case V.Heard{Con{+w, +why}, +sure} V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      failing(i, Con{w, why}, sure, j, t, eh, hj, h)

def again_ok(j: V.Job, +i: D.Instance, t: V.Tried, hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), V.Job.again(j, t)):
  match j t hj h:
    case V.Job{+asked, +p, +old, +step, +choices, +fit} V.Tried{+world, +x, +parts, +ones, _, _, _} Sp.And{ej, _} Sp.Tried.Of{_, _, ps, os, _, _, _}:
      Sp.And{Equal.cong(V.Job, V.Job, j3 => {\{V.Job: asked2 => p2 => _ => step2 => choices2 => fit2 => V.Job{asked2, p2, V.Part.known(step, parts, ones, p), step2, choices2, fit2}; \{}} : @j2: V.Job -> V.Job}(j3), V.Job{asked, p, old, step, choices, fit}, Sp.Job.over(asked, old, step, i, x), ej), J.old_ok(step, p, parts, ones, D.Instance.fill(i, world), ps, os)}

def few_ok(few: Bool, +ks: Names(), +j: V.Job, +i: D.Instance, +t: V.Tried, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.few(few, ks, j, t)):
  match few:
    case True{}:
      +t2 = V.Tried.small(ks, t)
      +t1 = V.Job.again(j, t2)
      +h2 : Sp.Tried.Ok(i, V.Tried.small(ks, t)) = {\{V.Tried: world2 => +x => _ => +ones2 => _ => _ => _ => \{Sp.Tried.Of: en2 => +ex2 => ps2 => os2 => fs2 => rs2 => gs2 => (+as = Q.Shelf.names(x, ks); +ds = D.Instance.fill(i, world2); +ea = Sb.taken(x, ds, ex2, ks); Sp.Tried.Of{en2, ex2, ps2, Sm.part_ok(as, True{}, x, ds, V.Ones.part(as, False{}, x, ones2), ex2, ks, ea, Sm.part_ok(as, False{}, x, ds, ones2, ex2, ks, ea, os2)), fs2, rs2, gs2}); \{}}; \{}} : @t4: V.Tried -> @h3: Sp.Tried.Ok(i, t4) -> Sp.Tried.Ok(i, V.Tried.small(ks, t4))}(t, h)
      {\{V.Told: +y2 => shown => e2 => (+t3 = t2; {\{V.Tried: world => _ => _ => ones => _ => _ => _ => \{Sp.Tried.Of: en => ex => ps => os => fs => rs => gs => Sp.Tried.Of{en, ex, ps, Sm.reads_ok(shown, ones, D.Instance.fill(i, world), os), fs, rs, gs}; \{}}; \{}} : @t22: V.Tried -> @h22: Sp.Tried.Ok(i, t22) -> Sp.Tried.Ok(i, V.Tried.shown(shown, t22))}(V.Tried.heard(y2, t1, t3), heard_ok(y2, t1, i, t3, Sp.Heard.fresh{Equal.sym(V.Heard, y2, V.Job.heard(t1, V.Tried.x(t3)), e2)}, again_ok(j, i, t2, {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => h4 => h4; \{}} : @t5: V.Tried -> @h4: Sp.Job.Ok(i, V.Tried.world(t5), V.Tried.x(t5), j) -> Sp.Job.Ok(i, V.Tried.world(V.Tried.small(ks, t5)), V.Tried.x(V.Tried.small(ks, t5)), j)}(t, hj), h2), h2))); \{}} : @y3: V.Told -> @e2: {Sm.Told.h(y3) == V.Job.heard(t1, V.Tried.x(t2)) : V.Heard} -> Sp.Tried.Ok(i, V.Tried.told(y3, t1, t2))}(V.Job.told(t1, V.Tried.x(t2)), Sm.job_told(t1, V.Tried.x(t2)))
    case False{}:
      heard_ok(V.Job.heard(j, V.Tried.x(t)), j, i, t, Sp.Heard.fresh{{==}}, hj, h)

def run_ok(j: V.Job, +i: D.Instance, +t: V.Tried, hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.run(j, t)):
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few_ok(V.Names.few(ks, step, V.Part.ks(p)), ks, j, i, t, hj, h)

# One unit after the other
# ------------------------

def Work.Ok(+i: D.Instance, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Sp.Tried.Ok(i, t)
    case V.Work.run{+t, r}:
      Sp.And<Sp.Tried.Ok(i, t), Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r)>

def want(+ws: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>, h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>) ->
  Work.Ok(i, V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances)):
  match ws:
    case Nil{}:
      h
    case Con{V.Want{+ks, +step}, +rest}:
      match h:
        case Sp.Tried.Of{_, _, +ps, +os, _, +rs, _}:
          +k : J.Known<i, world, parts, ones> = J.Known{ps, os}
          +j0 = V.Job.of(V.Wants.names(ws), Nat.max(step, V.Wants.step(rest)), i, x, parts, ones)
          {\{V.Taken: _ => _ => \{Sp.Tried.Of: en => ex => ps2 => os2 => fs => _ => gs => \{Sp.And: a => b => Sp.And{Sp.Tried.Of{en, ex, ps2, os2, fs, b, gs}, a}; \{}}; \{}}; \{}} : @y2: V.Taken -> @h2: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances> -> @k2: J.Taken.Ok(i, world, x, y2) -> Work.Ok(i, V.Work.taken(y2, world, x, parts, ones, fails, glances))}(V.Runs.best(runs, Nat.max(step, V.Wants.step(rest)), V.Job.pick(j0, u => V.Wants.plain(ws, over), ks, Nat.max(step, V.Wants.step(rest)), i, x, parts, ones), Sl.Instance.open(i)), h, J.best(runs, Nat.max(step, V.Wants.step(rest)), V.Job.pick(j0, u => V.Wants.plain(ws, over), ks, Nat.max(step, V.Wants.step(rest)), i, x, parts, ones), Sl.Instance.open(i), i, world, x, rs, J.job_pick(j0, u => V.Wants.plain(ws, over), ks, Nat.max(step, V.Wants.step(rest)), i, world, x, parts, ones, k, J.job_of(V.Wants.names(ws), Nat.max(step, V.Wants.step(rest)), i, world, x, parts, ones, k))))

def work_of(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +h: Sp.Tried.Ok(i, t)) -> Work.Ok(i, V.Work.of(t, i, names, over, qs, again)):
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      +t1 = V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      By.bool(Bool.or(V.Wants.any(ws), Bool.not(again)), first => Work.Ok(i, V.Work.then(first, ws, u => t1, i, over, world, x, parts, ones, fails, runs, glances)), want(ws, i, over, world, x, parts, ones, fails, runs, glances, h), want(t1, i, over, world, x, parts, ones, fails, runs, glances, h))

def wait(t: V.Tried, -r: V.Run, -i: D.Instance, h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r)) -> Sp.Tried.Ok(i, V.Tried.wait(t, r)):
  match t h:
    case V.Tried{_, _, _, _, _, _, _} Sp.Tried.Of{en, ex, ps, os, fs, rs, gs}:
      Sp.Tried.Of{en, ex, ps, os, fs, Sp.And{hr, rs}, gs}

def Worked.Ok(-i: D.Instance, x: V.Worked) -> Data:
  match x:
    case V.Worked{_, t}:
      Sp.Tried.Ok(i, t)

def ok.of2(-i: D.Instance, y: V.Worked & V.Stay) -> Data:
  Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y))


# A new world
# -----------

def given_length(open: Names(), +ds: Defs()) -> {List.length(&2, Bk.Term, V.World.given(open, ds)) == List.length(&2, List<&2, Word(8n)>, open) : Nat}:
  match open:
    case Nil{}:
      {==}
    case Con{_, rest}:
      %given_length(rest, ds) : {1n+List.length(&2, Bk.Term, V.World.given(rest, ds)) == 1n+_ : Nat}
      {==}

def tried_new(i: D.Instance) -> Sp.Tried.Ok(i, V.Instance.tried(i)):
  match i:
    case D.Instance{+ds, +open}:
      Sp.Tried.Of{given_length(open, ds), Sp.For.of{{==}}, Unit{}, Unit{}, Unit{}, Unit{}, Unit{}}

def given_world(i: D.Instance) -> {V.Tried.world(V.Instance.tried(i)) == Te.given.open(i) : World()}:
  match i:
    case D.Instance{_, _}:
      {==}

# a new compiled instance
def compiled(+i: D.Instance) -> Sp.Represents(V.Compiled.of(i), i):
  Sp.Compiled.Of{{==}, {==}, {==}, given_world(i), {==}, {==}, tried_new(i), Unit{}, Unit{}}
