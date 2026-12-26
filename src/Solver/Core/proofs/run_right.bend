import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../run.bend as R
import ../run_law.bend as Rl
import ./run_cut.bend as Cu
import ./run_parts.bend as Pt
import ./run_claim.bend as Cl

# One run gives a right answer, whatever the search tries
# =======================================================

def Claim(a: List<&2, Word(8n)>, question: Maybe<List<&2, Bk.Def>>) -> Type:
  Rl.Answer.Claim(Rl.Tagged.book(a, 49), question)

def other_none(a: Maybe<List<&2, Bk.Def>>) -> Rl.Answer.Claim(a, None{}):
  match a:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

# The question
# ------------

def ask_v(q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +open: List<&2, List<&2, Word(8n)>>, v: Bk.Term, +o: Bool, +ds: List<&2, Bk.Def>, +ss: List<&2, List<&2, Word(8n)>>, search: R.Search(), +e: Cu.Each(ss, ds)) ->
  Claim(R.Run.ask(Some{R.Part{Bk.Def{k, Bk.Term.Enu{open}, v, o}, q}}, ss, search), Some{Con{Bk.Def{k, Bk.Term.Enu{open}, v, o}, ds}}):
  match v:
    case Bk.Term.Enu{+goals}:
      Cl.tries(search(open, goals, ss), False{}, ss, k, open, goals, o, ds, e)
    case Bk.Term.Var{x0}:
      Unit{}
    case Bk.Term.Ref{x0}:
      Unit{}
    case Bk.Term.Ann{x0, x1}:
      Unit{}
    case Bk.Term.Let{x0, x1, x2}:
      Unit{}
    case Bk.Term.Typ{x0}:
      Unit{}
    case Bk.Term.Min{x0, x1}:
      Unit{}
    case Bk.Term.All{x0, x1, x2}:
      Unit{}
    case Bk.Term.Lam{x0, x1}:
      Unit{}
    case Bk.Term.App{x0, x1, x2}:
      Unit{}
    case Bk.Term.Sig{x0, x1, x2}:
      Unit{}
    case Bk.Term.Tup{x0, x1, x2}:
      Unit{}
    case Bk.Term.Prj{x0}:
      Unit{}
    case Bk.Term.Lab{x0}:
      Unit{}
    case Bk.Term.Mat{x0, x1, x2}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{x0, x1, x2}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{x0, x1, x2}:
      Unit{}

def ask_t(q: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, T: Bk.Term, +v: Bk.Term, +o: Bool, +ds: List<&2, Bk.Def>, +ss: List<&2, List<&2, Word(8n)>>, search: R.Search(), +e: Cu.Each(ss, ds)) ->
  Claim(R.Run.ask(Some{R.Part{Bk.Def{k, T, v, o}, q}}, ss, search), Some{Con{Bk.Def{k, T, v, o}, ds}}):
  match T:
    case Bk.Term.Enu{+open}:
      ask_v(q, k, open, v, o, ds, ss, search, e)
    case Bk.Term.Var{x0}:
      Unit{}
    case Bk.Term.Ref{x0}:
      Unit{}
    case Bk.Term.Ann{x0, x1}:
      Unit{}
    case Bk.Term.Let{x0, x1, x2}:
      Unit{}
    case Bk.Term.Typ{x0}:
      Unit{}
    case Bk.Term.Min{x0, x1}:
      Unit{}
    case Bk.Term.All{x0, x1, x2}:
      Unit{}
    case Bk.Term.Lam{x0, x1}:
      Unit{}
    case Bk.Term.App{x0, x1, x2}:
      Unit{}
    case Bk.Term.Sig{x0, x1, x2}:
      Unit{}
    case Bk.Term.Tup{x0, x1, x2}:
      Unit{}
    case Bk.Term.Prj{x0}:
      Unit{}
    case Bk.Term.Lab{x0}:
      Unit{}
    case Bk.Term.Mat{x0, x1, x2}:
      Unit{}
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{x0, x1, x2}:
      Unit{}
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{x0, x1, x2}:
      Unit{}

def cut_right(c: Maybe<&2, List<&2, List<&2, Word(8n)>>>, es: List<&2, Bk.Def>, search: R.Search(), e: Cu.Each.maybe(c, es)) -> Claim(R.Run.cut(c, search), Some{es}):
  match c es e:
    case None{} Nil{} e:
      Unit{}
    case None{} Con{d, ds} e:
      Unit{}
    case Some{Nil{}} Nil{} e:
      Unit{}
    case Some{Nil{}} Con{d, ds} e:
      Empty.absurd(Claim(R.Run.cut(Some{Nil{}}, search), Some{Con{d, ds}}), e)
    case Some{Con{q, ss}} Nil{} e:
      Empty.absurd(Claim(R.Run.cut(Some{Con{q, ss}}, search), Some{Nil{}}), e)
    case Some{Con{+q, +ss}} Con{Bk.Def{+k, +T, +v, +o}, +ds} Cu.Both{one, e}:
      %Equal.sym(Maybe<&2, R.Part>, R.Part.of(q), Some{R.Part{Bk.Def{k, T, v, o}, q}}, Pt.part_of(q, Bk.Def{k, T, v, o}, one)) : Claim(R.Run.ask(_, ss, search), Some{Con{Bk.Def{k, T, v, o}, ds}})
      ask_t(q, k, T, v, o, ds, ss, search, e)

def read_right(m: Maybe<List<&2, Bk.Def>>, +bs: List<&2, Word(8n)>, search: R.Search(), h: {Bk.Book.read(bs) == m : Maybe<List<&2, Bk.Def>>}) -> Claim(R.Run.cut(R.Cut.of(bs), search), m):
  match m h:
    case None{} h:
      other_none(Rl.Tagged.book(R.Run.cut(R.Cut.of(bs), search), 49))
    case Some{es} h:
      cut_right(R.Cut.of(bs), es, search, Cu.cut_is(bs, es, h))

def if_right(is_ask: Bool, +bs: List<&2, Word(8n)>, search: R.Search()) -> Claim(R.Run.if(is_ask, bs, search), Rl.Tagged.book.if(is_ask, bs)):
  match is_ask:
    case True{}:
      read_right(Bk.Book.read(bs), bs, search, {==})
    case False{}:
      Unit{}

def run_right(i: List<&2, Word(8n)>, search: R.Search()) -> Claim(R.Run.with(i, search), Rl.Tagged.book(i, 81)):
  match i:
    case Nil{}:
      Unit{}
    case Con{b, bs}:
      if_right(Sd.Byte.is_eq(b, Sd.Byte.from_u32(81)), bs, search)
