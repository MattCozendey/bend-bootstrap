import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/part.bend as Pa
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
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

# All work keeps what the compiled instance holds
# ===============================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Defs() -> Data:
  List<&2, Bk.Def>

def World() -> Data:
  List<&2, Bk.Term>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# The parts that are kept
# -----------------------

def out_if(less: Bool, -x: V.Part, -rest: List<&2, V.Part>, -P: V.Part -> Data, a: P(x), b: Sp.Every(V.Part, rest, P)) -> Sp.Every(V.Part, V.Parts.out.if(less, x, rest), P):
  match less:
    case True{}:
      b
    case False{}:
      Sp.And{a, b}

def out(ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.out(ps, p), P):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Sp.And{a, b}:
      out_if(V.Part.is_less(x, p), x, V.Parts.out(rest, p), P, a, out(rest, p, P, b))

def add(+ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, a: P(p), h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.add(p, ps), P):
  Sp.And{a, out(ps, p, P, h)}

def put(b: Bool, +ps: List<&2, V.Part>, +p: V.Part, -P: V.Part -> Data, a: Is(b) -> P(p), h: Sp.Every(V.Part, ps, P)) -> Sp.Every(V.Part, V.Parts.put(b, p, ps), P):
  match b:
    case True{}:
      add(ps, p, P, a({==}), h)
    case False{}:
      h

# The names that rest on nothing refused are some of the names
# ------------------------------------------------------------

def Free.in(x: Y.Free, +all: Names()) -> Data:
  match x:
    case Y.Free{free, _, _}:
      Ou.In(free, all)

def free_if(hit: Bool, +k: List<&2, Word(8n)>, x: Y.Free, +all: Names(), hk: Is(Th.Names.has(all, k)), h: Free.in(x, all)) -> Free.in(Y.Free.if(hit, k, x), all):
  match hit x:
    case True{} Y.Free{free, s, _}:
      h
    case False{} Y.Free{free, s, _}:
      K.and.i(Th.Names.has(all, k), Th.Names.within(free, all), hk, h)

def free_pass(ks: Names(), +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +x: Y.Free, +all: Names(), +hk: Ou.In(ks, all), h: Free.in(x, all)) -> Free.in(Y.Free.pass(ks, refs, x), all):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      +b = Y.Free.hit(x, k, Y.Refs.list(Nm.Trie.get(Names(), k, refs)))
      free_pass(rest, refs, Y.Free.if(b, k, x), all, K.and.r(Th.Names.has(all, k), Th.Names.within(rest, all), hk), free_if(b, k, x, all, K.and.l(Th.Names.has(all, k), Th.Names.within(rest, all), hk), h))

def free_close(n: Nat, x: Y.Free, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +all: Names(), h: Free.in(x, all)) -> Ou.In(Y.Free.close(n, x, refs), all):
  match n x:
    case 1n+m Y.Free{+free, +s, True{}}:
      free_close(m, Y.Free.pass(free, refs, Y.Free{Nil{}, s, False{}}), refs, all, free_pass(free, refs, Y.Free{Nil{}, s, False{}}, all, h, {==}))
    case 1n+m Y.Free{free, s, False{}}:
      h
    case 0n Y.Free{free, s, more}:
      h

def free_in(x: Y.Index, +ks: Names(), +s: Nm.Trie<Bool>) -> Ou.In(Y.Index.free(x, ks, s), ks):
  match x:
    case Y.Index{+refs, _}:
      free_close(List.length(&2, List<&2, Word(8n)>, ks), Y.Free{ks, s, True{}}, refs, ks, Ou.in_self(ks))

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

# all is accepted, so the part is one that the solver can keep
def all_ok(+i: D.Instance, +world: World(), -x: Sh.Shelf, +p: V.Part, r: Ran<i, world, x, p, V.Heard{Nil{}, True{}}>) -> Sp.Part.Ok(i, world, p):
  match r:
    case Ran{+old, mp, xs, hc, ho}:
      Sp.And{mp, Rc.cleared(D.Instance.fill(i, world), Sp.Part.ks(p), old, Nil{}, Sp.Part.ks(p), Ou.in_self(Sp.Part.ks(p)), hc, {==}, xs, ho)}

def fine_if(sure: Bool, +ds: Defs(), +ps: Names(), +old: Names(), +why: List<&2, V.Why>, +cs: Names(), +b: Bool, +c: Bool, +h: Is(Bool.and(sure, Bool.and(Bool.not(b), c))), +hp: Ou.In(cs, ps), hw: Is(c) -> Is(Sl.Defs.within(D.Defs.keep(ds, cs), cs)),
  hm: Is(Bool.not(b)) -> {V.Whys.meet(why, V.Marks.of(cs)) == False{} : Bool}, xs: Sp.KnownsIn(ds, old, 0n, ds), ho: R.Heard.Ok(D.Defs.keep(ds, ps), V.Marks.of(old), V.Heard{why, sure})) -> Sp.Piece<cs, D.Defs.keep(ds, cs)>:
  match sure ho:
    case True{} R.Heard.Of{_, ec}:
      Rc.facts_piece(ds, ps, cs, hp, hw(K.and.r(Bool.not(b), c, h)), Rc.facts(ds, ds, ps, old, 0n, why, cs, Pa.drop_zero(ds), hp, hm(K.and.l(Bool.not(b), c, h)), xs, ec))
    case False{} _:
      K.ff(Sp.Piece<cs, D.Defs.keep(ds, cs)>, h)

# a part of the ones that are not refused
def fine_ok(ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +i: D.Instance, +world: World(), +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +p: V.Part, hp: Ou.In(ks, Sp.Part.ks(p)), r: Ran<i, world, x, p, V.Heard{why, sure}>,
  h: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p))) -> Sp.Every(V.Part, V.Parts.fine(ks, sure, why, x, parts), p => Sp.Part.Ok(i, world, p)):
  match ks r:
    case Nil{} _:
      h
    case Con{+k, +rest} Ran{+old, _, xs, _, ho}:
      +cs : Names() = Con{k, rest}
      +b = V.Whys.meet(why, V.Marks.of(cs))
      +c = Y.Index.is_closed(Sh.Shelf.x(x), cs, V.Marks.of(cs))
      put(Bool.and(sure, Bool.and(Bool.not(b), c)), parts, V.Part.of(cs), p => Sp.Part.Ok(i, world, p),
        e => Sp.And{{==}, fine_if(sure, D.Instance.fill(i, world), Sp.Part.ks(p), old, why, cs, b, c, e, hp, y => Ix.is_closed(x, D.Instance.fill(i, world), ex, cs, y), y => Rc.not_true(b, y), xs, ho)}, h)

def Heard.sure(h: V.Heard) -> Bool:
  match h:
    case V.Heard{_, sure}:
      sure

# a run that is not sure keeps no new part
def fine_false(ks: Names(), +why: List<&2, V.Why>, +x: Sh.Shelf, +parts: List<&2, V.Part>, -i: D.Instance, -world: World(), h: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p))) ->
  Sp.Every(V.Part, V.Parts.fine(ks, False{}, why, x, parts), p => Sp.Part.Ok(i, world, p)):
  match ks:
    case Nil{}:
      h
    case Con{_, _}:
      h

# the same, for what the core said, fresh or the one that stays (which is never sure)
def fine_heard(+ks: Names(), +sure: Bool, +why: List<&2, V.Why>, +x: Sh.Shelf, +parts: List<&2, V.Part>, +i: D.Instance, +world: World(), +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +j: V.Job, +hp: Ou.In(ks, Sp.Part.ks(V.Job.p(j))),
  +hj: Sp.Job.Ok(i, world, x, j), eh: Sp.Heard.Of<i, world, x, j, V.Heard{why, sure}>, h: Sp.Every(V.Part, parts, p => Sp.Part.Ok(i, world, p))) -> Sp.Every(V.Part, V.Parts.fine(ks, sure, why, x, parts), p => Sp.Part.Ok(i, world, p)):
  match eh:
    case Sp.Heard.fresh{e}:
      fine_ok(ks, sure, why, x, parts, i, world, ex, V.Job.p(j), hp, ran(j, i, world, x, V.Heard{why, sure}, ex, hj, e), h)
    case Sp.Heard.kept{bs, _, _, e, _, _, _}:
      +w = Sp.Heard.why(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}))
      %Equal.cong(V.Heard, Bool, y => Heard.sure(y), V.Heard{w, False{}}, V.Heard{why, sure}, e) : Sp.Every(V.Part, V.Parts.fine(ks, _, why, x, parts), p => Sp.Part.Ok(i, world, p))
      fine_false(ks, why, x, parts, i, world, h)

# all is accepted, fresh or by the one that stays
def all_heard(+i: D.Instance, +world: World(), +x: Sh.Shelf, +ex: Sp.Shelf.For<x, D.Instance.fill(i, world)>, +j: V.Job, +hj: Sp.Job.Ok(i, world, x, j), eh: Sp.Heard.Of<i, world, x, j, V.Heard{Nil{}, True{}}>) -> Sp.Part.Ok(i, world, V.Job.p(j)):
  match eh:
    case Sp.Heard.fresh{e}:
      all_ok(i, world, x, V.Job.p(j), ran(j, i, world, x, V.Heard{Nil{}, True{}}, ex, hj, e))
    case Sp.Heard.kept{bs, _, _, e, _, _, _}:
      +w = Sp.Heard.why(V.Heard.of(V.Kept.book(V.Job.asked(j), x), bs, 0n, Nil{}, True{}))
      K.ff(Sp.Part.Ok(i, world, V.Job.p(j)), Equal.cong(V.Heard, Bool, y => Heard.sure(y), V.Heard{w, False{}}, V.Heard{Nil{}, True{}}, e))

def fails_add(fs: List<&2, V.Failed>, -f: V.Failed, -P: V.Failed -> Data, e: Sp.Every(V.Failed, fs, P), p: P(f)) -> Sp.Every(V.Failed, V.Fails.add(fs, f), P):
  match fs e:
    case Nil{} _:
      Sp.And{p, Unit{}}
    case Con{x, rest} Sp.And{px, e}:
      Sp.And{px, fails_add(rest, f, P, e, p)}

def Failing(+i: D.Instance, +why: List<&2, V.Why>, +sure: Bool, +j: V.Job, t: V.Tried) -> Data:
  match t:
    case V.Tried{world, +x, parts, ones, fails, runs, _}:
      Sp.Tried.Ok(i, V.Tried{world, x, V.Parts.fine(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), V.Whys.marks(why)), sure, why, x, parts), ones, V.Fails.add(fails, V.Failed{j, why, sure}), runs, Nm.Trie.empty{}})

def part_ks(p: V.Part) -> {V.Part.ks(p) == Sp.Part.ks(p) : Names()}:
  match p:
    case V.Part{_, _}:
      {==}

def free_part(+x: Y.Index, +p: V.Part, +s: Nm.Trie<Bool>) -> Ou.In(Y.Index.free(x, V.Part.ks(p), s), Sp.Part.ks(p)):
  %part_ks(p) : Ou.In(Y.Index.free(x, V.Part.ks(p), s), _)
  free_in(x, V.Part.ks(p), s)

def failing(+i: D.Instance, +why: List<&2, V.Why>, +sure: Bool, +j: V.Job, t: V.Tried, +eh: Sp.Heard.Of<i, V.Tried.world(t), V.Tried.x(t), j, V.Heard{why, sure}>, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Failing(i, why, sure, j, t):
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, _} Sp.Tried.Of{en, +ex, ps, os, fs, rs, _}:
      Sp.Tried.Of{
        en, ex, fine_heard(Y.Index.free(Sh.Shelf.x(x), V.Part.ks(V.Job.p(j)), V.Whys.marks(why)), sure, why, x, parts, i, world, ex, j, free_part(Sh.Shelf.x(x), V.Job.p(j), V.Whys.marks(why)), hj, eh, ps),
        os, fails_add(fails, V.Failed{j, why, sure}, f => Sp.Failed.Ok(i, world, x, f), fs, Sp.And{hj, eh}), rs, Unit{}}

def heard_ok(y: V.Heard, +j: V.Job, +i: D.Instance, t: V.Tried, +eh: Sp.Heard.Of<i, V.Tried.world(t), V.Tried.x(t), j, y>, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.heard(y, j, t)):
  match y t h:
    case V.Heard{Nil{}, True{}} V.Tried{+world, +x, +parts, ones, fails, runs, glances} Sp.Tried.Of{en, +ex, ps, os, fs, rs, gs}:
      Sp.Tried.Of{en, ex, add(parts, V.Job.p(j), p => Sp.Part.Ok(i, world, p), all_heard(i, world, x, ex, j, hj, eh), ps), os, fs, rs, gs}
    case V.Heard{Nil{}, False{}} V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      failing(i, Nil{}, False{}, j, V.Tried{world, x, parts, ones, fails, runs, glances}, eh, hj, h)
    case V.Heard{Con{+w, +why}, +sure} V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      failing(i, Con{w, why}, sure, j, V.Tried{world, x, parts, ones, fails, runs, glances}, eh, hj, h)

# What was read is only a guess, and the small books add only 1s that stand

def shown_ok(shown: List<&2, V.Shown>, -i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.shown(shown, t)):
  match t h:
    case V.Tried{world, x, parts, +ones, fails, runs, glances} Sp.Tried.Of{en, ex, ps, os, fs, rs, gs}:
      Sp.Tried.Of{en, ex, ps, Sm.reads_ok(shown, ones, D.Instance.fill(i, world), os), fs, rs, gs}

def told_ok(y: V.Told, +j: V.Job, +i: D.Instance, t: V.Tried, e: {Sm.Told.h(y) == V.Job.heard(j, V.Tried.x(t)) : V.Heard}, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.told(y, j, t)):
  match y:
    case V.Told{+y, shown}:
      +t = t
      shown_ok(shown, i, V.Tried.heard(y, j, t), heard_ok(y, j, i, t, Sp.Heard.fresh{Equal.sym(V.Heard, y, V.Job.heard(j, V.Tried.x(t)), e)}, hj, h))

def ask_ok(+j: V.Job, +i: D.Instance, +t: V.Tried, hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.ask(j, t)):
  told_ok(V.Job.told(j, V.Tried.x(t)), j, i, t, Sm.job_told(j, V.Tried.x(t)), hj, h)

def small_ok(+ks: Names(), +i: D.Instance, t: V.Tried, h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.small(ks, t)):
  match t h:
    case V.Tried{+world, +x, parts, +ones, fails, runs, glances} Sp.Tried.Of{en, +ex, ps, os, fs, rs, gs}:
      +as = Q.Shelf.names(x, ks)
      +ds = D.Instance.fill(i, world)
      +ea = Sb.taken(x, ds, ex, ks)
      Sp.Tried.Of{en, ex, ps, Sm.part_ok(as, True{}, x, ds, V.Ones.part(as, False{}, x, ones), ex, ks, ea, Sm.part_ok(as, False{}, x, ds, ones, ex, ks, ea, os)), fs, rs, gs}

# the job with another list of what is known
def Job.put(j: V.Job, old: V.Part) -> V.Job:
  match j:
    case V.Job{asked, p, _, step, choices, fit}:
      V.Job{asked, p, old, step, choices, fit}

def again_job(+asked: Names(), +p: V.Part, +old: V.Part, +step: Nat, +choices: List<&2, Sl.Choice>, +fit: Bool, +i: D.Instance, +world: World(), +x: Sh.Shelf, +old2: V.Part, ej: {V.Job{asked, p, old, step, choices, fit} == Sp.Job.over(asked, old, step, i, x) : V.Job}, o: J.OldOk(D.Instance.fill(i, world), p, step, old2)) ->
  Sp.Job.Ok(i, world, x, V.Job{asked, p, old2, step, choices, fit}):
  Sp.And{Equal.cong(V.Job, V.Job, j => Job.put(j, old2), V.Job{asked, p, old, step, choices, fit}, Sp.Job.over(asked, old, step, i, x), ej), o}

def again_ok(j: V.Job, +i: D.Instance, t: V.Tried, hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), V.Job.again(j, t)):
  match j t hj h:
    case V.Job{+asked, +p, +old, +step, +choices, +fit} V.Tried{+world, +x, +parts, +ones, _, _, _} Sp.And{ej, _} Sp.Tried.Of{_, _, ps, os, _, _, _}:
      again_job(asked, p, old, step, choices, fit, i, world, x, V.Part.known(step, parts, ones, p), ej, J.old_ok(step, p, parts, ones, D.Instance.fill(i, world), ps, os))

def small_job(-ks: Names(), -i: D.Instance, t: V.Tried, -j: V.Job, h: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j)) -> Sp.Job.Ok(i, V.Tried.world(V.Tried.small(ks, t)), V.Tried.x(V.Tried.small(ks, t)), j):
  match t:
    case V.Tried{_, _, _, _, _, _, _}:
      h

def few_ok(few: Bool, +ks: Names(), +j: V.Job, +i: D.Instance, +t: V.Tried, +hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), +h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.few(few, ks, j, t)):
  match few:
    case True{}:
      +t2 = V.Tried.small(ks, t)
      +h2 : Sp.Tried.Ok(i, V.Tried.small(ks, t)) = small_ok(ks, i, t, h)
      ask_ok(V.Job.again(j, t2), i, t2, again_ok(j, i, t2, small_job(ks, i, t, j, hj), h2), h2)
    case False{}:
      heard_ok(V.Job.heard(j, V.Tried.x(t)), j, i, t, Sp.Heard.fresh{{==}}, hj, h)

def run_ok(j: V.Job, +i: D.Instance, +t: V.Tried, hj: Sp.Job.Ok(i, V.Tried.world(t), V.Tried.x(t), j), h: Sp.Tried.Ok(i, t)) -> Sp.Tried.Ok(i, V.Tried.run(j, t)):
  match j:
    case V.Job{+asked, +p, +old, +step, +choices, +fit}:
      +ks = V.Names.out(V.Part.ks(p), V.Part.s(old))
      few_ok(V.Names.few(ks, step, V.Part.ks(p)), ks, V.Job{asked, p, old, step, choices, fit}, i, t, hj, h)

# One unit after the other
# ------------------------

def Work.Ok(+i: D.Instance, w: V.Work) -> Data:
  match w:
    case V.Work.idle{t}:
      Sp.Tried.Ok(i, t)
    case V.Work.run{+t, r}:
      Sp.And<Sp.Tried.Ok(i, t), Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r)>

def taken(y: V.Taken, -i: D.Instance, -world: World(), -x: Sh.Shelf, -parts: List<&2, V.Part>, -ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, -runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>, h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>, k: J.Taken.Ok(i, world, x, y)) ->
  Work.Ok(i, V.Work.taken(y, world, x, parts, ones, fails, glances)):
  match y h k:
    case V.Taken{r, more} Sp.Tried.Of{en, ex, ps, os, fs, _, gs} Sp.And{a, b}:
      Sp.And{Sp.Tried.Of{en, ex, ps, os, fs, b, gs}, a}

def job(+ws: List<&2, V.Want>, +ks: Names(), +step: Nat, +i: D.Instance, +over: Nm.Trie<Bool>, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>, h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>) ->
  Work.Ok(i, V.Work.job(ws, ks, step, i, over, world, x, parts, ones, fails, runs, glances)):
  match h:
    case Sp.Tried.Of{en, ex, +ps, +os, fs, +rs, gs}:
      +k : J.Known<i, world, parts, ones> = J.Known{ps, os}
      +j0 = V.Job.of(V.Wants.names(ws), step, i, x, parts, ones)
      taken(V.Runs.best(runs, step, V.Job.pick(j0, u => V.Wants.plain(ws, over), ks, step, i, x, parts, ones), Sl.Instance.open(i)), i, world, x, parts, ones, fails, runs, glances, Sp.Tried.Of{en, ex, ps, os, fs, rs, gs},
        J.best(runs, step, V.Job.pick(j0, u => V.Wants.plain(ws, over), ks, step, i, x, parts, ones), Sl.Instance.open(i), i, world, x, rs,
          J.job_pick(j0, u => V.Wants.plain(ws, over), ks, step, i, world, x, parts, ones, k, J.job_of(V.Wants.names(ws), step, i, world, x, parts, ones, k))))

def want(ws: List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>, h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>) ->
  Work.Ok(i, V.Work.want(ws, i, over, world, x, parts, ones, fails, runs, glances)):
  match ws:
    case Nil{}:
      h
    case Con{V.Want{+ks, +step}, +rest}:
      job(Con{V.Want{ks, step}, rest}, ks, Nat.max(step, V.Wants.step(rest)), i, over, world, x, parts, ones, fails, runs, glances, h)

def then(first: Bool, ws: List<&2, V.Want>, more: Unit -> List<&2, V.Want>, +i: D.Instance, +over: Nm.Trie<Bool>, +world: World(), +x: Sh.Shelf, +parts: List<&2, V.Part>, +ones: Nm.Trie<O.One>, -fails: List<&2, V.Failed>, +runs: List<&2, V.Run>, -glances: Nm.Trie<V.Glance>, h: Sp.Tried.Of<i, world, x, parts, ones, fails, runs, glances>) ->
  Work.Ok(i, V.Work.then(first, ws, more, i, over, world, x, parts, ones, fails, runs, glances)):
  match first:
    case True{}:
      want(ws, i, over, world, x, parts, ones, fails, runs, glances, h)
    case False{}:
      want(more(Unit{}), i, over, world, x, parts, ones, fails, runs, glances, h)

def work_of(t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, h: Sp.Tried.Ok(i, t)) -> Work.Ok(i, V.Work.of(t, i, names, over, qs, again)):
  match t h:
    case V.Tried{+world, +x, +parts, +ones, +fails, +runs, +glances} h:
      +ws = V.Wants.of(qs, names, False{}, x, parts, ones, fails, Sl.Instance.open(i), over)
      then(Bool.or(V.Wants.any(ws), Bool.not(again)), ws, u => V.Wants.of(qs, names, True{}, x, parts, ones, fails, Sl.Instance.open(i), over), i, over, world, x, parts, ones, fails, runs, glances, h)

def wait(t: V.Tried, -r: V.Run, -i: D.Instance, h: Sp.Tried.Ok(i, t), hr: Sp.Run.Ok(i, V.Tried.world(t), V.Tried.x(t), r)) -> Sp.Tried.Ok(i, V.Tried.wait(t, r)):
  match t h:
    case V.Tried{world, x, parts, ones, fails, runs, glances} Sp.Tried.Of{en, ex, ps, os, fs, rs, gs}:
      Sp.Tried.Of{en, ex, ps, os, fs, Sp.And{hr, rs}, gs}

def Worked.Ok(-i: D.Instance, x: V.Worked) -> Data:
  match x:
    case V.Worked{_, t}:
      Sp.Tried.Ok(i, t)

# A new world
# -----------

def given_length(open: Names(), +ds: Defs()) -> {List.length(&2, Bk.Term, V.World.given(open, ds)) == List.length(&2, List<&2, Word(8n)>, open) : Nat}:
  match open:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bk.Term, V.World.given(rest, ds)), List.length(&2, List<&2, Word(8n)>, rest), given_length(rest, ds))

def tried_new(i: D.Instance) -> Sp.Tried.Ok(i, V.Instance.tried(i)):
  match i:
    case D.Instance{+ds, +open}:
      Sp.Tried.Of{given_length(open, ds), Sp.For.of{{==}}, Unit{}, Unit{}, Unit{}, Unit{}, Unit{}}

def given_world(i: D.Instance) -> {V.Tried.world(V.Instance.tried(i)) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : World()}:
  match i:
    case D.Instance{_, _}:
      {==}

# a new compiled instance
def compiled(+i: D.Instance) -> Sp.Represents(V.Compiled.of(i), i):
  Sp.Compiled.Of{{==}, {==}, {==}, given_world(i), {==}, {==}, tried_new(i), Unit{}, Unit{}}
