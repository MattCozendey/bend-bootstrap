import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Ss
import ../swaps.bend as Sw
import ../parts.bend as Pt
import ./part_runs.bend as PR
import ./swap_main.bend as SM

# From the whole book to the compiled one
# =======================================
#
# Claim.whole: Claim.part, then Claim.same.

def fst(-A: Type, -B: Type, x: Sigma<A, _ => B>) -> A:
  match x:
    case (a, _):
      a

def snd(-A: Type, -B: Type, x: Sigma<A, _ => B>) -> B:
  match x:
    case (_, b):
      b

def same_result(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, +n: Nat) -> {Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))) == Pg.Program.result(ps, Ev.Eval.steps(n, ps, Pg.Program.start(i))) : Maybe<&2, List<&2, Word(8n)>>}:
  fst((@+n: Nat -> {Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))) == Pg.Program.result(ps, Ev.Eval.steps(n, ps, Pg.Program.start(i))) : Maybe<&2, List<&2, Word(8n)>>}), (@+as: List<&2, List<&2, Word(8n)>> -> @+ns: List<&2, Nat> -> {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{ps}, ns, i, as) : Maybe<&2, Ss.Session.Trace>}), PR.part()(ds, ps, part, i))(n)

def same_trace(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, +ns: List<&2, Nat>) -> {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{ps}, ns, i, as) : Maybe<&2, Ss.Session.Trace>}:
  snd((@+n: Nat -> {Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))) == Pg.Program.result(ps, Ev.Eval.steps(n, ps, Pg.Program.start(i))) : Maybe<&2, List<&2, Word(8n)>>}), (@+as: List<&2, List<&2, Word(8n)>> -> @+ns: List<&2, Nat> -> {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{ps}, ns, i, as) : Maybe<&2, Ss.Session.Trace>}), PR.part()(ds, ps, part, i))(as, ns)

def gives_part(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, -o: List<&2, Word(8n)>, x: Sw.Gives(ds, i, o)) -> Sw.Gives(ps, i, o):
  match x:
    case (+n, h):
      (n, (%same_result(ds, ps, part, i, n) : {_ == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; h))

def gives_whole(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, -o: List<&2, Word(8n)>, x: Sw.Gives(ps, i, o)) -> Sw.Gives(ds, i, o):
  match x:
    case (+n, h):
      (n, (%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))), Pg.Program.result(ps, Ev.Eval.steps(n, ps, Pg.Program.start(i))), same_result(ds, ps, part, i, n)) : {_ == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; h))

def traces_part(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, x: Sw.Traces(ds, i, as, tr)) -> Sw.Traces(ps, i, as, tr):
  match x:
    case (+ns, h):
      (ns, (%same_trace(ds, ps, part, i, as, ns) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))

def traces_whole(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, +as: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace, x: Sw.Traces(ps, i, as, tr)) -> Sw.Traces(ds, i, as, tr):
  match x:
    case (+ns, h):
      (ns, (%Equal.sym(Maybe<&2, Ss.Session.Trace>, Ss.Session.gives.of(Some{ds}, ns, i, as), Ss.Session.gives.of(Some{ps}, ns, i, as), same_trace(ds, ps, part, i, as, ns)) : {_ == Some{tr} : Maybe<&2, Ss.Session.Trace>}; h))

def to(-A: Type, -B: Type, -C: Type, f: A -> B, g: B -> C) -> A -> C:
  x => g(f(x))

def both(-A: Type, -B: Type, -C: Type, f: A -> B, b: B -> A, x: Sw.Iff(B, C)) -> Sw.Iff(A, C):
  (g, h) = x
  (to(A, B, C, f, g), to(C, B, A, h, b))

def whole.of(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>, +part: Pt.Book.Part(ds, ps), +i: List<&2, Word(8n)>, -es: List<&2, Bk.Def>, x: Sigma<(@+o: List<&2, Word(8n)> -> Sw.Iff(Sw.Gives(ps, i, o), Sw.Gives(es, i, o))), _ => (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Sw.Iff(Sw.Traces(ps, i, as, tr), Sw.Traces(es, i, as, tr)))>) -> Sigma<(@+o: List<&2, Word(8n)> -> Sw.Iff(Sw.Gives(ds, i, o), Sw.Gives(es, i, o))), _ => (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Sw.Iff(Sw.Traces(ds, i, as, tr), Sw.Traces(es, i, as, tr)))>:
  match x:
    case (r, s):
      ((+o => both(Sw.Gives(ds, i, o), Sw.Gives(ps, i, o), Sw.Gives(es, i, o), (y => gives_part(ds, ps, part, i, o, y)), (y => gives_whole(ds, ps, part, i, o, y)), r(o))),
       (+as => +tr => both(Sw.Traces(ds, i, as, tr), Sw.Traces(ps, i, as, tr), Sw.Traces(es, i, as, tr), (y => traces_part(ds, ps, part, i, as, tr, y)), (y => traces_whole(ds, ps, part, i, as, tr, y)), s(as, tr))))

# Claim.whole
def whole() -> Pt.Claim.whole():
  +ds => +ps => +rs => +es => +part => +book => +fits => +i => whole.of(ds, ps, part, i, es, SM.same()(ps, rs, es, book, fits, i))
