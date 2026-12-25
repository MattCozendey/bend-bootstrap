import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as D
import ../laws.bend as L
import ../run.bend as R
import ../run_law.bend as Rl
import ../write.bend as W
import ./write.bend as Wp
import ./laws.bend as Pl
import ./run_cut.bend as Cu
import ./run_judge.bend as J
import ./run_parts.bend as Pt

# What a found answer owes
# ========================

# The goals
# ---------

# there is a def
type HasIn<-m: Maybe<Bk.Def>> is Data:
  HasIn{d: Bk.Def, e: {m == Some{d} : Maybe<Bk.Def>}}

def has_if(b: Bool, +d: Bk.Def, -r: Maybe<Bk.Def>, -m: Bool, h: Cu.Tr(Bool.or(b, m)), rec: Cu.Tr(m) -> HasIn<r>) -> HasIn<Ev.Book.get.if(b, d, r)>:
  match b:
    case True{}:
      HasIn{d, {==}}
    case False{}:
      rec(h)

def has_go(ps: List<&2, R.Part>, ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Cu.Tr(Th.Names.has(R.Parts.names(ps), k)), e: Pt.Ok(ps, ds)) -> HasIn<Ev.Book.get(ds, k)>:
  match ps ds e:
    case Nil{} Nil{} e:
      K.ff(HasIn<Ev.Book.get(Nil{}, k)>, h)
    case Nil{} Con{d, ds} e:
      Empty.absurd(HasIn<Ev.Book.get(Con{d, ds}, k)>, e)
    case Con{R.Part{d, bs}, ps} Nil{} e:
      Empty.absurd(HasIn<Ev.Book.get(Nil{}, k)>, e)
    case Con{R.Part{d, bs}, +ps} Con{Bk.Def{+n, +T, +v, +o}, +ds} Cu.Both{ed, Cu.Both{_, e}}:
      has_if(Sd.Name.is_eq(n, k), Bk.Def{n, T, v, o}, Ev.Book.get(ds, k), Th.Names.has(R.Parts.names(ps), k),
        (%ed : Cu.Tr(Bool.or(Sd.Name.is_eq(R.Def.name(_), k), Th.Names.has(R.Parts.names(ps), k))); h), h2 => has_go(ps, ds, k, h2, e))

def proven_of(-fs: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, -g: List<&2, Word(8n)>, z: HasIn<Ev.Book.get(D.Defs.keep(fs, ks), g)>,
  b: Sigma<D.Defs.Good(D.Defs.keep(fs, ks), 0n, D.Defs.keep(fs, ks)), _ => L.Defs.Distinct(D.Defs.keep(fs, ks))>) -> D.Proven<fs, g>:
  match z:
    case HasIn{d, e}:
      (good, _) = b
      D.Proven{ks, d, e, good}

def Kept(+fs: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  L.Founds(D.Defs.keep(fs, ks), List.length(&2, Bk.Def, D.Defs.keep(fs, ks)))

# each goal is a def of the part of the book that the core accepted
def goals_of(goals: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, R.Part>, +e: Pt.Ok(ps, D.Defs.keep(fs, ks)),
  +h: Cu.Tr(R.Names.in(goals, R.Marks.of(R.Parts.names(ps)))), +b: Kept(fs, ks)) -> Rl.Goals.Proven(fs, goals):
  match goals:
    case Nil{}:
      Unit{}
    case Con{+g, +rest}:
      +s = R.Marks.of(R.Parts.names(ps))
      (proven_of(fs, ks, g,
          has_go(ps, D.Defs.keep(fs, ks), g,
            (%Pt.marks(R.Parts.names(ps), g) : Cu.Tr(_); K.and.l(R.Marks.has(g, s), R.Names.in(rest, s), h)), e),
          Pl.Law.Book()(D.Defs.keep(fs, ks), b)),
        goals_of(rest, fs, ks, ps, e, K.and.r(R.Marks.has(g, s), R.Names.in(rest, s), h), b))

# A yes
# -----

# what a yes for the bytes that were chosen owes
def Chosen.ok(v: R.Verdict, fs: List<&2, Bk.Def>, goals: List<&2, List<&2, Word(8n)>>) -> Type:
  match v:
    case R.Verdict.yes{}:
      Rl.Found.Claim(fs, goals)
    case _:
      Unit

def yes_goals(v: R.Verdict, +g: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, R.Part>, +e: Pt.Ok(ps, D.Defs.keep(fs, ks)),
  h: Cu.Tr(R.Names.in(Con{g, rest}, R.Marks.of(R.Parts.names(ps)))), b: J.Verdict.ok(v, D.Defs.keep(fs, ks), List.length(&2, Bk.Def, D.Defs.keep(fs, ks)))) -> Chosen.ok(v, fs, Con{g, rest}):
  match v:
    case R.Verdict.yes{}:
      goals_of(Con{g, rest}, fs, ks, ps, e, h, b)
    case R.Verdict.no{}:
      Unit{}
    case R.Verdict.open{}:
      Unit{}

def goals_if(here: Bool, +g: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, R.Part>, +e: Pt.Ok(ps, D.Defs.keep(fs, ks)),
  eh: {R.Names.in(Con{g, rest}, R.Marks.of(R.Parts.names(ps))) == here : Bool}) -> Chosen.ok(R.Judge.chosen(R.Goals.if(here, ps)), fs, Con{g, rest}):
  match here:
    case False{}:
      Unit{}
    case True{}:
      yes_goals(R.Judge.of(R.Parts.bytes(ps)), g, rest, fs, ks, ps, e, eh, J.judge_of(R.Parts.bytes(ps), D.Defs.keep(fs, ks), Pt.bytes_of(ps, D.Defs.keep(fs, ks), e)))

def yes_book(v: R.Verdict, +fs: List<&2, Bk.Def>, b: J.Verdict.ok(v, fs, List.length(&2, Bk.Def, fs))) -> Chosen.ok(v, fs, Nil{}):
  match v:
    case R.Verdict.yes{}:
      Pl.Law.Book()(fs, b)
    case R.Verdict.no{}:
      Unit{}
    case R.Verdict.open{}:
      Unit{}

def reached(+ks: List<&2, List<&2, Word(8n)>>, +ps: List<&2, R.Part>, +g: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>, e: Pt.Ok(ps, fs)) ->
  Chosen.ok(R.Judge.chosen(R.Goals.of(R.Parts.keep(ps, R.Marks.of(ks)), Con{g, rest})), fs, Con{g, rest}):
  +qs = R.Parts.keep(ps, R.Marks.of(ks))
  goals_if(R.Names.in(Con{g, rest}, R.Marks.of(R.Parts.names(qs))), g, rest, fs, ks, qs, Pt.keep_of(ps, fs, ks, e), {==})

def chosen_of(+ps: List<&2, R.Part>, goals: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>, +e: Pt.Ok(ps, fs)) -> Chosen.ok(R.Judge.chosen(R.Chosen.of(ps, goals)), fs, goals):
  match goals:
    case Nil{}:
      yes_book(R.Judge.of(R.Parts.bytes(ps)), fs, J.judge_of(R.Parts.bytes(ps), fs, Pt.bytes_of(ps, fs, e)))
    case Con{+g, +rest}:
      reached(R.Reach.go(R.Reach.turns(R.Bytes.count(g, 0)), R.Reach{Con{g, rest}, Nm.Trie.empty{}, Nil{}}, R.Parts.index(ps, Nm.Trie.empty{})), ps, g, rest, fs, e)

def chosen_parts(ps: Maybe<&2, List<&2, R.Part>>, +ds: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>, +goals: List<&2, List<&2, Word(8n)>>, +world: List<&2, Bk.Term>, e: Pt.Ok.maybe(ps, ds)) ->
  Chosen.ok(R.Judge.chosen(R.Chosen.parts(ps, open, goals, world)), D.Defs.fill(ds, open, world), goals):
  match ps:
    case None{}:
      Unit{}
    case Some{+ps}:
      chosen_of(R.Parts.fill(ps, open, world), goals, D.Defs.fill(ds, open, world), Pt.fill_of(ps, ds, open, world, e))

# a book with no open def is the filled one
def fill_none(ds: List<&2, Bk.Def>, -world: List<&2, Bk.Term>) -> {D.Defs.fill(ds, Nil{}, world) == ds : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, l => Con{Bk.Def{k, T, v, o}, l}, D.Defs.fill(rest, Nil{}, world), rest, fill_none(rest, world))

def chosen(open: List<&2, List<&2, Word(8n)>>, goals: List<&2, List<&2, Word(8n)>>, +ss: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +world: List<&2, Bk.Term>, +e: Cu.Each(ss, ds)) ->
  Chosen.ok(R.Judge.chosen(R.Chosen(ss, open, goals, world)), D.Defs.fill(ds, open, world), goals):
  match open goals:
    case Nil{} Nil{}:
      %Equal.sym(List<&2, Bk.Def>, D.Defs.fill(ds, Nil{}, world), ds, fill_none(ds, world)) : Chosen.ok(R.Judge.of(ss), _, Nil{})
      yes_book(R.Judge.of(ss), ds, J.judge_of(ss, ds, e))
    case Nil{} Con{+g, +gs}:
      chosen_parts(R.Parts.of(ss), ds, Nil{}, Con{g, gs}, world, Pt.parts_of(ss, ds, e))
    case Con{+n, +ns} +goals:
      chosen_parts(R.Parts.of(ss), ds, Con{n, ns}, goals, world, Pt.parts_of(ss, ds, e))

# The answer
# ----------

def bodies_is(vs: List<&2, Bk.Term>) -> {Rl.Defs.bodies(R.Bodies.defs(vs)) == vs : List<&2, Bk.Term>}:
  match vs:
    case Nil{}:
      {==}
    case Con{v, rest}:
      Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, l => Con{v, l}, Rl.Defs.bodies(R.Bodies.defs(rest)), rest, bodies_is(rest))

# what the bytes a owe as an answer to the question
def Owes(a: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +open: List<&2, List<&2, Word(8n)>>, +goals: List<&2, List<&2, Word(8n)>>, +o: Bool, +ds: List<&2, Bk.Def>) -> Type:
  Rl.Answer.Claim(Rl.Tagged.book(a, 49), Some{Con{Bk.Def{k, Bk.Term.Enu{open}, Bk.Term.Enu{goals}, o}, ds}})

def owes_no(sure: Bool, -k: List<&2, Word(8n)>, -open: List<&2, List<&2, Word(8n)>>, -goals: List<&2, List<&2, Word(8n)>>, -o: Bool, -ds: List<&2, Bk.Def>) -> Owes(R.Answer.no(sure), k, open, goals, o, ds):
  match sure:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def owes_found(+world: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -open: List<&2, List<&2, Word(8n)>>, -goals: List<&2, List<&2, Word(8n)>>, -o: Bool, -ds: List<&2, Bk.Def>,
  c: Rl.Found.Claim(D.Defs.fill(ds, open, world), goals)) -> Owes(R.Answer.found(world), k, open, goals, o, ds):
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(W.Write.book(R.Bodies.defs(world))), Some{R.Bodies.defs(world)}, Wp.read_write(R.Bodies.defs(world))) :
    Rl.Answer.Claim(_, Some{Con{Bk.Def{k, Bk.Term.Enu{open}, Bk.Term.Enu{goals}, o}, ds}})
  %Equal.sym(List<&2, Bk.Term>, Rl.Defs.bodies(R.Bodies.defs(world)), world, bodies_is(world)) : Rl.Found.Claim(D.Defs.fill(ds, open, _), goals)
  c

def tries_next(v: R.Verdict, +world: List<&2, Bk.Term>, whole: Bool, -go: Bool -> List<&2, Word(8n)>, -k: List<&2, Word(8n)>, -open: List<&2, List<&2, Word(8n)>>, -goals: List<&2, List<&2, Word(8n)>>, -o: Bool, -ds: List<&2, Bk.Def>,
  c: Chosen.ok(v, D.Defs.fill(ds, open, world), goals), rec: @s: Bool -> Owes(go(s), k, open, goals, o, ds)) -> Owes(R.Tries.next(v, world, whole, go), k, open, goals, o, ds):
  match v:
    case R.Verdict.yes{}:
      owes_found(world, k, open, goals, o, ds, c)
    case R.Verdict.no{}:
      rec(whole)
    case R.Verdict.open{}:
      rec(False{})

def tries(worlds: List<&2, List<&2, Bk.Term>>, sure: Bool, +ss: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +open: List<&2, List<&2, Word(8n)>>, +goals: List<&2, List<&2, Word(8n)>>, -o: Bool, +ds: List<&2, Bk.Def>, +e: Cu.Each(ss, ds)) ->
  Owes(R.Tries.of(worlds, sure, ss, open, goals), k, open, goals, o, ds):
  match worlds:
    case Nil{}:
      owes_no(sure, k, open, goals, o, ds)
    case Con{+w, +rest}:
      tries_next(R.Judge.chosen(R.Chosen(ss, open, goals, w)), w, List.is_empty(&2, List<&2, Word(8n)>, open), s => R.Tries.of(rest, s, ss, open, goals), k, open, goals, o, ds,
        chosen(open, goals, ss, ds, w, e), s => tries(rest, s, ss, k, open, goals, o, ds, e))
