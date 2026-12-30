import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev
import ../Program/impl.bend as Pg
import ../Session/impl.bend as Ss
import ./swaps.bend as Sw
import ./form.bend as Fo

# A part of a book
# ================
#
# The compiler takes from the whole book ds only the part ps that main needs. Main gives the same
# from ps as from ds, in the same number of steps.
#
#   Claim.part   the program and the session of ps give what those of ds give
#   Claim.whole  and so do those of es, which is ps with calls swapped by laws (swaps.bend)

def Def.body(d: Maybe<Bk.Def>) -> Maybe<Bk.Term>:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Some{v}
    case None{}:
      None{}

# each name that can run in t has the same body in ps as in ds: a type, and the motive of a
# rewrite, never run
def Term.Kept(t: Bk.Term, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  match t:
    case Bk.Term.Ref{+k}:
      {Def.body(Ev.Book.get(ds, k)) == Def.body(Ev.Book.get(ps, k)) : Maybe<Bk.Term>}
    case Bk.Term.Ann{x, _}:
      Term.Kept(x, ds, ps)
    case Bk.Term.Let{_, v, f}:
      Sigma<&2, &2, Term.Kept(v, ds, ps), _ => Term.Kept(f, ds, ps)>
    case Bk.Term.Min{a, b}:
      Sigma<&2, &2, Term.Kept(a, ds, ps), _ => Term.Kept(b, ds, ps)>
    case Bk.Term.Lam{_, f}:
      Term.Kept(f, ds, ps)
    case Bk.Term.App{_, f, x}:
      Sigma<&2, &2, Term.Kept(f, ds, ps), _ => Term.Kept(x, ds, ps)>
    case Bk.Term.Tup{_, a, b}:
      Sigma<&2, &2, Term.Kept(a, ds, ps), _ => Term.Kept(b, ds, ps)>
    case Bk.Term.Prj{h}:
      Term.Kept(h, ds, ps)
    case Bk.Term.Mat{_, h, m}:
      Sigma<&2, &2, Term.Kept(h, ds, ps), _ => Term.Kept(m, ds, ps)>
    case Bk.Term.Rwt{e, _, f}:
      Sigma<&2, &2, Term.Kept(e, ds, ps), _ => Term.Kept(f, ds, ps)>
    case _:
      Unit

# and in the body of each def of rest
def Defs.Kept(rest: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{_, _, v, _}, tail}:
      Sigma<&2, &2, Term.Kept(v, ds, ps), _ => Defs.Kept(tail, ds, ps)>

# ps is a part of ds that main can run in
def Book.Part(+ds: List<&2, Bk.Def>, +ps: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, Term.Kept(Bk.Term.Ref{Pg.Program.name.main()}, ds, ps), _ => Defs.Kept(ps, ds, ps)>

def Claim.part() -> Type:
  @+ds: List<&2, Bk.Def> -> @+ps: List<&2, Bk.Def> -> @+part: Book.Part(ds, ps) -> @+i: List<&2, Word(8n)> ->
  Sigma<(@+n: Nat -> {Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))) == Pg.Program.result(ps, Ev.Eval.steps(n, ps, Pg.Program.start(i))) : Maybe<&2, List<&2, Word(8n)>>}), _ =>
    (@+as: List<&2, List<&2, Word(8n)>> -> @+ns: List<&2, Nat> -> {Ss.Session.gives.of(Some{ds}, ns, i, as) == Ss.Session.gives.of(Some{ps}, ns, i, as) : Maybe<&2, Ss.Session.Trace>})>

# ds is the user's program, ps the part that the compiler checks, and es the book that it compiles
def Claim.whole() -> Type:
  @+ds: List<&2, Bk.Def> -> @+ps: List<&2, Bk.Def> -> @+rs: List<&2, Sw.Rule> -> @+es: List<&2, Bk.Def> ->
  @+part: Book.Part(ds, ps) -> @+book: Sw.Swapped<ps, rs, es> -> @+fits: {Fo.Main.fits(ps) == True{} : Bool} -> @+i: List<&2, Word(8n)> ->
  Sigma<(@+o: List<&2, Word(8n)> -> Sw.Iff(Sw.Gives(ds, i, o), Sw.Gives(es, i, o))), _ =>
    (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Sw.Iff(Sw.Traces(ds, i, as, tr), Sw.Traces(es, i, as, tr)))>
