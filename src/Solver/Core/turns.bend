import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ../impl.bend as S
import ../spec.bend as D
import ../laws.bend as Old
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./proposal.bend as Pr
import ./solver.bend as V

# The turns of the search
# =======================
#
# After `done`, a question that rests on a hole gets bodies from a proposer, and the core judges each try. This file has
# all of it but the proposer (./search.bend): Compiled.turn does one step, or says that a proposer is to be asked, and
# Compiled.give takes what it said. Nothing is known of that, so any list will do.
#
# A try that leaves no hole of the question open is a world: the core gets all that the question rests on, and a found
# world is kept (Compiled.more). With a hole left, the core gets the same with a head for each hole. What it then accepts
# is good whatever body the hole gets, so the new bodies stay.

# The bodies of a try
# -------------------

def Choices.fresh.if(is_open: Bool, k: List<&2, Word(8n)>, v: Bk.Term, rest: List<&2, Sl.Choice>, none: List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match is_open:
    case True{}:
      Con{Sl.Choice{k, v}, rest}
    case False{}:
      none

# the choices for the open holes, one for each
def Choices.fresh(cs: List<&2, Sl.Choice>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Choice>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{+k, v}, +rest}:
      Choices.fresh.if(Th.Names.has(open, k), k, v, Choices.fresh(rest, Sl.Names.drop(open, k)), Choices.fresh(rest, open))

def Names.in(ks: List<&2, List<&2, Word(8n)>>, +p: V.Part) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      V.Names.left.if(Bool.not(V.Part.has(p, k)), k, Names.in(rest, p))

def Choices.none(cs: List<&2, Sl.Choice>) -> Bool:
  Bool.not(V.Choices.any(cs))

# A try in its world
# ------------------

# new: the bodies that are tried. all: these, and the ones that stay. t: the world of all of them. p: what the question
# rests on in it. heads: the holes that are left in p
type Trial is Data:
  Trial{new: List<&2, Sl.Choice>, all: List<&2, Sl.Choice>, t: V.Tried, p: V.Part, heads: List<&2, List<&2, Word(8n)>>, step: Nat}

def Trial.at(+t: V.Tried, new: List<&2, Sl.Choice>, +all: List<&2, Sl.Choice>, open: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>, step: Nat) -> Trial:
  +p = V.Names.part(ks, V.Tried.x(t))
  Trial{new, all, t, p, Names.in(V.Names.left(open, V.Choices.names(all)), p), step}

def Trial.with(+new: List<&2, Sl.Choice>, filled: List<&2, Sl.Choice>, +i: S.Instance, world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, step: Nat) -> Trial:
  +all = List.append(&2, Sl.Choice, new, filled)
  Trial.at(V.Tried.new(V.World.with(Sl.Instance.open(i), world, all), i), new, all, Sl.Instance.open(i), ks, step)

def Trial.of(cs: List<&2, Sl.Choice>, +filled: List<&2, Sl.Choice>, +i: S.Instance, world: List<&2, Bk.Term>, ks: List<&2, List<&2, Word(8n)>>, step: Nat) -> Trial:
  Trial.with(Choices.fresh(cs, V.Names.left(Sl.Instance.open(i), V.Choices.names(filled))), filled, i, world, ks, step)

# one unit for each def, as for a run
def Trial.price(x: Trial) -> U32:
  match x:
    case Trial{_, _, _, p, _, step}:
      U32.max(1, U32.add(V.Step.units(step), U32.from_nat(V.Part.size(p))))

# What the core says of a try
# ---------------------------

# found: the question is found in the world t. stays: the new bodies stay, and whole: so does all else but the holes.
# more: the core gave up at a new body, so it gets more room. hints: what it refused
type Judged is Data:
  Judged.found{t: V.Tried}
  Judged.stays{all: List<&2, Sl.Choice>, whole: Bool, hints: List<&2, Sl.Hint>}
  Judged.more{}
  Judged.refused{hints: List<&2, Sl.Hint>}

def Judged.none(more: Bool, hints: List<&2, Sl.Hint>) -> Judged:
  match more:
    case True{}:
      Judged.more{}
    case False{}:
      Judged.refused{hints}

# with no hole left: the run of the question, as it is for the world that the book gives
def Judged.world.if(found: Bool, +t: V.Tried, +ks: List<&2, List<&2, Word(8n)>>, +p: V.Part, +open: List<&2, List<&2, Word(8n)>>) -> Judged:
  match found:
    case True{}:
      Judged.found{t}
    case False{}:
      +fs = V.Tried.fails(t)
      Judged.none(Bool.not(V.Fails.are_last(fs, ks, p, open)), V.Fails.hints(fs, ks, p, open))

def Judged.world(+t: V.Tried, +ks: List<&2, List<&2, Word(8n)>>, p: V.Part, open: List<&2, List<&2, Word(8n)>>) -> Judged:
  Judged.world.if(V.Tried.has(t, ks), t, ks, p, open)

# the defs that were not accepted, but the heads: a head as such never is
def Whys.out.if(is_head: Bool, w: V.Why, rest: List<&2, V.Why>) -> List<&2, V.Why>:
  match is_head:
    case True{}:
      rest
    case False{}:
      Con{w, rest}

def Whys.out(why: List<&2, V.Why>, +heads: List<&2, List<&2, Word(8n)>>) -> List<&2, V.Why>:
  match why:
    case Nil{}:
      Nil{}
    case Con{V.Why{j, +k, b}, rest}:
      Whys.out.if(Th.Names.has(heads, k), V.Why{j, k, b}, Whys.out(rest, heads))

def Whys.none(why: List<&2, V.Why>) -> Bool:
  match why:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Headed.put(ok: Bool, choices: List<&2, Sl.Choice>, heads: List<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, b: Word(8n), rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match ok:
    case True{}:
      Con{Sl.Hint.headed{choices, heads, k, b}, rest}
    case False{}:
      rest

# The refusals. plain is right for the defs that are opaque as it says (Sl.Headed.book)
def Whys.headed(why: List<&2, V.Why>, +choices: List<&2, Sl.Choice>, +heads: List<&2, List<&2, Word(8n)>>, +plain: Bool, +book: List<&2, Bk.Def>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match why:
    case Nil{}:
      rest
    case Con{V.Why{_, +k, +b}, more}:
      Whys.headed(more, choices, heads, plain, book,
        Headed.put(Bool.and(Sl.Letter.refuses(Sd.Byte.to_u32(b)), Bool.pick(Bool, plain, Sl.Defs.is_opaque(book, k), Bool.not(Sl.Defs.is_opaque(book, k)))), choices, heads, k, b, rest))

def Whys.hints.if(fit: Bool, why: List<&2, V.Why>, choices: List<&2, Sl.Choice>, heads: List<&2, List<&2, Word(8n)>>, plain: Bool, book: List<&2, Bk.Def>) -> List<&2, Sl.Hint>:
  match fit:
    case True{}:
      Whys.headed(why, choices, heads, plain, book, Nil{})
    case False{}:
      Nil{}

# the choices that the hint lists are all bodies of holes in the part, but for the heads
def Whys.hints(why: List<&2, V.Why>, +choices: List<&2, Sl.Choice>, heads: List<&2, List<&2, Word(8n)>>, plain: Bool, +i: S.Instance) -> List<&2, Sl.Hint>:
  Whys.hints.if(Sl.Choices.fit(choices, Sl.Instance.open(i), Sl.Defs.names(Old.Instance.book(i))), why, choices, heads, plain, Old.Instance.book(i))

# new: the names of the new bodies
def Judged.heads.if(good: Bool, all: List<&2, Sl.Choice>, +why: List<&2, V.Why>, sure: Bool, new: Nm.Trie<Bool>, step: Nat, hints: List<&2, Sl.Hint>) -> Judged:
  match good:
    case True{}:
      Judged.stays{all, Bool.and(sure, Whys.none(why)), hints}
    case False{}:
      Judged.none(Bool.and(Bool.not(Nat.is_le(2n, step)), V.Whys.gave_up(why, new)), hints)

def Judged.heads.of(+why: List<&2, V.Why>, +sure: Bool, +new: Nm.Trie<Bool>, all: List<&2, Sl.Choice>, choices: List<&2, Sl.Choice>, heads: List<&2, List<&2, Word(8n)>>, plain: Bool, step: Nat, i: S.Instance) -> Judged:
  Judged.heads.if(Bool.and(sure, Bool.not(V.Whys.meet(why, new))), all, why, sure, new, step, Whys.hints(why, choices, heads, plain, i))

def Judged.heads(h: V.Heard, +heads: List<&2, List<&2, Word(8n)>>, new: List<&2, Sl.Choice>, all: List<&2, Sl.Choice>, choices: List<&2, Sl.Choice>, plain: Bool, step: Nat, i: S.Instance) -> Judged:
  match h:
    case V.Heard{why, sure}:
      Judged.heads.of(Whys.out(why, heads), sure, V.Marks.of(V.Choices.names(new)), all, choices, heads, plain, step, i)

def Choices.opaque(cs: List<&2, Sl.Choice>, book: List<&2, Bk.Def>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{Sl.Choice{k, _}, _}:
      Sl.Defs.is_opaque(book, k)

def Core.sized(step: Nat, +ds: List<&2, Bk.Def>) -> V.Heard:
  V.Core.heard(V.Sizes.of(step, ds), ds)

def Trial.judge(x: Trial, +ks: List<&2, List<&2, Word(8n)>>, +i: S.Instance) -> Judged:
  match x:
    case Trial{_, _, +t, p, Nil{}, step}:
      Judged.world(V.Tried.run(V.Job.of(ks, step, i, V.Tried.x(t)), t), ks, p, Sl.Instance.open(i))
    case Trial{+new, all, t, p, Con{+h, +hs}, +step}:
      +ds = V.Part.book(p, Y.Index.ds(V.Tried.x(t)))
      +plain = Choices.opaque(new, Old.Instance.book(i))
      Judged.heads(Core.sized(step, Sl.Defs.headed(ds, Con{h, hs}, plain)), Con{h, hs}, new, all,
        V.Choices.of(ds, V.Names.left(Sl.Instance.open(i), Con{h, hs})), plain, step, i)

# The turn of a question
# ----------------------

# the highest turn that a proposer gets
def LAST() -> U32:
  10

def Hints.kept(cs: List<&2, Sl.Choice>, hints: List<&2, Sl.Hint>, new: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match cs:
    case Nil{}:
      List.append(&2, Sl.Hint, hints, new)
    case Con{_, _}:
      hints

# New bodies stay, but not when the core gives up at another def that it accepted before: what was whole stays whole, so
# that a partial result that was told is never lost
def Turn.stay(was: Bool, whole: Bool, t: V.Turn, all: List<&2, Sl.Choice>, hints: List<&2, Sl.Hint>) -> V.Turn:
  match was whole t:
    case True{} False{} V.Turn{ks, filled, _, n, left, old, _}:
      V.Turn{ks, filled, True{}, n, left, old, 0}
    case _ whole V.Turn{ks, _, _, _, _, _, _}:
      V.Turn{ks, all, whole, 0, Nil{}, hints, 0}

# the turn after a try. The first try has no bodies: it says what the core refuses while the holes are open
def Judged.turn(j: Judged, t: V.Turn, +cs: List<&2, Sl.Choice>, step: Nat) -> V.Turn:
  match j t:
    case Judged.stays{all, whole, new} V.Turn{ks, filled, +was, n, left, +hints, paid}:
      Turn.stay(was, whole, V.Turn{ks, filled, was, n, left, hints, paid}, all, Hints.kept(cs, hints, new))
    case Judged.more{} V.Turn{ks, filled, whole, n, left, hints, _}:
      V.Turn{ks, filled, whole, n, Con{V.Try{cs, 1n+step}, left}, hints, 0}
    case Judged.refused{new} V.Turn{ks, filled, whole, n, left, hints, _}:
      V.Turn{ks, filled, whole, n, left, List.append(&2, Sl.Hint, hints, new), 0}
    case Judged.found{_} t:
      t

def Turn.ks(t: V.Turn) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case V.Turn{ks, _, _, _, _, _, _}:
      ks

def Turns.drop.if(is_it: Bool, t: V.Turn, rest: List<&2, V.Turn>) -> List<&2, V.Turn>:
  match is_it:
    case True{}:
      rest
    case False{}:
      Con{t, rest}

def Turns.drop(ts: List<&2, V.Turn>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, V.Turn>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+t, rest}:
      Turns.drop.if(V.Names.same(Turn.ks(t), ks), t, Turns.drop(rest, ks))

def Turns.put(ts: List<&2, V.Turn>, +t: V.Turn) -> List<&2, V.Turn>:
  Con{t, Turns.drop(ts, Turn.ks(t))}

def Turns.get.if(is_it: Bool, t: V.Turn, rest: V.Turn) -> V.Turn:
  match is_it:
    case True{}:
      t
    case False{}:
      rest

# the turn of the names, or a new one, whose first try has no bodies
def Turns.get(ts: List<&2, V.Turn>, +ks: List<&2, List<&2, Word(8n)>>) -> V.Turn:
  match ts:
    case Nil{}:
      V.Turn{ks, Nil{}, False{}, 0, [V.Try{Nil{}, 0n}], Nil{}, 0}
    case Con{+t, rest}:
      Turns.get.if(V.Names.same(Turn.ks(t), ks), t, Turns.get(rest, ks))

# Which question has the turn
# ---------------------------

def Asks.put(ok: Bool, ks: List<&2, List<&2, Word(8n)>>, rest: List<&2, List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match ok:
    case True{}:
      Con{ks, rest}
    case False{}:
      rest

def Tried.any(ts: List<&2, V.Tried>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Bool.or(V.Tried.has(t, ks), Tried.any(rest, ks))

# it rests on a hole, and no def of the part is there twice: else a hole could have two bodies
def Part.is_open(+p: V.Part, open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>) -> Bool:
  Bool.and(V.Part.meets(p, open), V.Names.are_once(V.Part.ks(p), names))

# not found, and a search can help
def Ask.wants(ask: V.Ask, names: Nm.Trie<Bool>, +open: List<&2, List<&2, Word(8n)>>, +t: V.Tried, more: List<&2, V.Tried>, rest: List<&2, List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match ask:
    case V.Ask.goals{+ks}:
      Asks.put(Bool.and(Part.is_open(V.Names.part(ks, V.Tried.x(t)), open, names), Bool.not(Tried.any(Con{t, more}, ks))), ks, rest)
    case _:
      rest

def Asks.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +open: List<&2, List<&2, Word(8n)>>, +t: V.Tried, +more: List<&2, V.Tried>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Ask.wants(V.Question.ask(q, names), names, open, t, more, Asks.of(rest, names, open, t, more))

# whole: each hole has a def
def Asks.if(whole: Bool, open: List<&2, List<&2, Word(8n)>>, qs: List<&2, S.Question>, names: Nm.Trie<Bool>, t: V.Tried, more: List<&2, V.Tried>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match whole open:
    case True{} Con{k, rest}:
      Asks.of(qs, names, Con{k, rest}, t, more)
    case _ _:
      Nil{}

# the names of the questions that the search is for. A book with no hole is not looked at
def Compiled.asks(c: V.Compiled, qs: List<&2, S.Question>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match c:
    case V.Compiled{i, names, _, whole, t, more, _}:
      Asks.if(whole, Sl.Instance.open(i), qs, names, t, more)

def Turn.n(t: V.Turn) -> U32:
  match t:
    case V.Turn{_, _, _, n, _, _, _}:
      n

def Turn.is_live(t: V.Turn) -> Bool:
  match t:
    case V.Turn{_, _, _, _, Con{_, _}, _, _}:
      True{}
    case V.Turn{_, _, _, n, Nil{}, _, _}:
      U32.is_le(n, LAST())

def Turn.least(is_live: Bool, t: V.Turn, rest: Maybe<&2, V.Turn>) -> Maybe<&2, V.Turn>:
  match is_live rest:
    case False{} rest:
      rest
    case True{} None{}:
      Some{t}
    case True{} Some{+u}:
      +t = t
      Some{Turns.get.if(U32.is_le(Turn.n(t), Turn.n(u)), t, u)}

# the question with the fewest turns, the first one of them
def Turns.pick(asks: List<&2, List<&2, List<&2, Word(8n)>>>, +ts: List<&2, V.Turn>) -> Maybe<&2, V.Turn>:
  match asks:
    case Nil{}:
      None{}
    case Con{ks, rest}:
      +t = Turns.get(ts, ks)
      Turn.least(Turn.is_live(t), t, Turns.pick(rest, ts))

# One step
# --------

# what a proposer is asked: bodies for the holes, in the turn n. ds: the book with the bodies that stay, and a head for
# each other hole. ks and filled say which book it is
type Order is Data:
  Order{ks: List<&2, List<&2, Word(8n)>>, filled: List<&2, Sl.Choice>, holes: List<&2, List<&2, Word(8n)>>, n: U32, ds: List<&2, Bk.Def>}

# fuel: what is left of it
type Next is Data:
  Next.done{}
  Next.wait{c: V.Compiled}
  Next.went{c: V.Compiled, fuel: U32}
  Next.ask{c: V.Compiled, fuel: U32, o: Order}

def Compiled.with(c: V.Compiled, t: V.Turn) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, at, more, turns}:
      V.Compiled{i, names, bad, whole, at, more, Turns.put(turns, t)}

# The world t comes last, so that what was found before stays the answer. The turn of the question is over
def Compiled.found(c: V.Compiled, t: V.Tried, ks: List<&2, List<&2, Word(8n)>>) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, at, more, turns}:
      V.Compiled{i, names, bad, whole, at, List.append(&2, V.Tried, more, [t]), Turns.put(turns, V.Turn{ks, Nil{}, False{}, U32.inc(LAST()), Nil{}, Nil{}, 0})}

def Compiled.judged(j: Judged, c: V.Compiled, +t: V.Turn, cs: List<&2, Sl.Choice>, step: Nat) -> V.Compiled:
  match j:
    case Judged.found{world}:
      Compiled.found(c, world, Turn.ks(t))
    case j:
      Compiled.with(c, Judged.turn(j, t, cs, step))

def Turn.pay(t: V.Turn, units: U32) -> V.Turn:
  match t:
    case V.Turn{ks, filled, whole, n, left, hints, paid}:
      V.Turn{ks, filled, whole, n, left, hints, U32.add(paid, units)}

# The step is done when all of it is paid. What is paid before stays in the turn
def Next.pay(enough: Bool, c: V.Compiled, t: V.Turn, need: U32, fuel: U32, act: V.Compiled -> V.Turn -> U32 -> Next) -> Next:
  match enough:
    case True{}:
      act(c, t, U32.sub(fuel, need))
    case False{}:
      Next.wait{Compiled.with(c, Turn.pay(t, fuel))}

def U32.less(+a: U32, +b: U32) -> U32:
  U32.sub(U32.max(a, b), b)

def Turn.paid(t: V.Turn) -> U32:
  match t:
    case V.Turn{_, _, _, _, _, _, paid}:
      paid

def Next.act(+need: U32, c: V.Compiled, t: V.Turn, +fuel: U32, act: V.Compiled -> V.Turn -> U32 -> Next) -> Next:
  Next.pay(U32.is_le(need, fuel), c, t, need, fuel, act)

def Turn.rest(t: V.Turn, left: List<&2, V.Try>) -> V.Turn:
  match t:
    case V.Turn{ks, filled, whole, n, _, hints, paid}:
      V.Turn{ks, filled, whole, n, left, hints, paid}

def Compiled.world(c: V.Compiled) -> List<&2, Bk.Term>:
  match c:
    case V.Compiled{_, _, _, _, t, _, _}:
      V.Tried.world(t)

def Compiled.tried(x: Trial, c: V.Compiled, +t: V.Turn, +cs: List<&2, Sl.Choice>, +step: Nat, rest: List<&2, V.Try>, i: S.Instance) -> V.Compiled:
  Compiled.judged(Trial.judge(x, Turn.ks(t), i), c, Turn.rest(t, rest), cs, step)

def Next.try(+x: Trial, cs: List<&2, Sl.Choice>, step: Nat, rest: List<&2, V.Try>, c: V.Compiled, +t: V.Turn, i: S.Instance, fuel: U32) -> Next:
  Next.act(U32.less(Trial.price(x), Turn.paid(t)), c, t, fuel, c => t => fuel => Next.went{Compiled.tried(x, c, t, cs, step, rest, i), fuel})

def Order.of(+ks: List<&2, List<&2, Word(8n)>>, filled: List<&2, Sl.Choice>, n: U32, +left: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>) -> Order:
  Order{ks, filled, Names.in(left, V.Names.part(ks, Y.Index.of(ds))), n, Sl.Defs.headed(ds, left, False{})}

def Order.at(ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, n: U32, i: S.Instance, world: List<&2, Bk.Term>) -> Order:
  match i:
    case S.Instance{+ds, +open}:
      Order.of(ks, filled, n, V.Names.left(open, V.Choices.names(filled)), D.Defs.fill(ds, open, V.World.with(open, world, filled)))

def Turn.order(t: V.Turn, i: S.Instance, world: List<&2, Bk.Term>) -> Order:
  match t:
    case V.Turn{ks, filled, _, n, _, _, _}:
      Order.at(ks, filled, n, i, world)

def Next.asked(+c: V.Compiled, t: V.Turn, fuel: U32) -> Next:
  Next.ask{c, fuel, Turn.order(t, V.Compiled.i(c), Compiled.world(c))}

# price: what the proposer costs in this turn
def Next.turn(+t: V.Turn, +c: V.Compiled, fuel: U32, price: U32 -> U32) -> Next:
  match t:
    case V.Turn{+ks, +filled, whole, +n, Con{V.Try{+cs, +step}, rest}, hints, paid}:
      Next.try(Trial.of(cs, filled, V.Compiled.i(c), Compiled.world(c), ks, step), cs, step, rest, c, V.Turn{ks, filled, whole, n, Con{V.Try{cs, step}, rest}, hints, paid}, V.Compiled.i(c), fuel)
    case V.Turn{ks, filled, whole, +n, Nil{}, hints, +paid}:
      Next.act(U32.less(U32.max(1, price(n)), paid), c, V.Turn{ks, filled, whole, n, Nil{}, hints, paid}, fuel, c => t => fuel => Next.asked(c, t, fuel))

def Next.of(t: Maybe<&2, V.Turn>, c: V.Compiled, fuel: U32, price: U32 -> U32) -> Next:
  match t:
    case None{}:
      Next.done{}
    case Some{t}:
      Next.turn(t, c, fuel, price)

def Compiled.turns(c: V.Compiled) -> List<&2, V.Turn>:
  match c:
    case V.Compiled{_, _, _, _, _, _, turns}:
      turns

# asks: the questions of the batch that the search is for (Compiled.asks).
def Compiled.turn(+c: V.Compiled, asks: List<&2, List<&2, List<&2, Word(8n)>>>, fuel: U32, price: U32 -> U32) -> Next:
  Next.of(Turns.pick(asks, Compiled.turns(c)), c, fuel, price)

def Tries.of(ps: List<&2, Pr.Proposal>) -> List<&2, V.Try>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Pr.Proposal.fill{Con{c, cs}, Nil{}}, rest}:
      Con{V.Try{Con{c, cs}, 0n}, Tries.of(rest)}
    case Con{Pr.Proposal.cut{Con{c, cs}, _}, rest}:
      Con{V.Try{Con{c, cs}, 0n}, Tries.of(rest)}
    case Con{_, rest}:
      Tries.of(rest)

def Turn.give(t: V.Turn, ps: List<&2, Pr.Proposal>) -> V.Turn:
  match t:
    case V.Turn{ks, filled, whole, n, left, hints, _}:
      V.Turn{ks, filled, whole, U32.inc(n), List.append(&2, V.Try, left, Tries.of(ps)), hints, 0}

# What a proposer said for the names, which may be anything. A cut is a try too: only the core refuses a body. Bodies
# with new goals are left out: no world of the instance has them
def Compiled.give(+c: V.Compiled, ks: List<&2, List<&2, Word(8n)>>, ps: List<&2, Pr.Proposal>) -> V.Compiled:
  Compiled.with(c, Turn.give(Turns.get(Compiled.turns(c), ks), ps))
