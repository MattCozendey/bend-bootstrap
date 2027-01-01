import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/impl.bend as Th
import ../../Compiler/Names/impl.bend as Nm
import ../spec.bend as S
import ./impl.bend as C
import ./laws.bend as L
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./shelf.bend as Sh
import ./proposal.bend as Pr
import ./solver.bend as V

# The turns of the search
# =======================
#
# After `done`, a question that rests on a hole gets bodies from a proposer, and the core judges each try. This file has
# all of it but the proposer (./search.bend): Compiled.turn does one step, or says that a proposer is to be asked, and
# Compiled.give takes what it said. Nothing is known of that, so any list will do.
#
# A try has the bodies of a proposal, and for the other holes the ones that stay from before. When it leaves no hole of
# the question open it is a world: the core gets all that the question rests on, and a found world is kept
# (Compiled.more). With a hole left, the core gets the same with a head for each hole. What it then accepts is good
# whatever body the hole gets. So the bodies of the try stay, when they do better than the ones from before.
# A proposal can also have goals, which are new defs that are still to find. No world of the instance has these, so
# nothing of it stays; but it can be a partial result.

# The bodies of a try
# -------------------

def Choices.fresh.if(is_open: Bool, k: List<&2, Word(8n)>, v: Bk.Term, rest: Unit -> List<&2, Sl.Choice>, none: Unit -> List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match is_open:
    case True{}:
      Con{Sl.Choice{k, v}, rest(Unit{})}
    case False{}:
      none(Unit{})

# the choices for the open holes, one for each
def Choices.fresh(cs: List<&2, Sl.Choice>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Choice>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{+k, v}, +rest}:
      Choices.fresh.if(Th.Names.has(open, k), k, v, u => Choices.fresh(rest, Sl.Names.drop(open, k)), u => Choices.fresh(rest, open))

def Names.in(ks: List<&2, List<&2, Word(8n)>>, +p: V.Part) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      V.Names.left.if(Bool.not(V.Part.has(p, k)), k, Names.in(rest, p))

def Choices.left.if(out: Bool, c: Sl.Choice, rest: List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match out:
    case True{}:
      rest
    case False{}:
      Con{c, rest}

# the choices for no one of the names
def Choices.left(cs: List<&2, Sl.Choice>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Choice>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{+k, v}, rest}:
      Choices.left.if(Th.Names.has(ks, k), Sl.Choice{k, v}, Choices.left(rest, ks))

# The places of the goals
# -----------------------

# a def k that gets a body, and the names that stand in it or in the goals before it
type Use is Data:
  Use{k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>}

# ds: defs that get the bodies of the choices, in the order of the book
def Uses.of(ds: List<&2, Bk.Def>, +cs: List<&2, Sl.Choice>) -> List<&2, Use>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, v, _}, rest}:
      Con{Use{k, Y.Term.refs(Sh.Choice.get(cs, k, v))}, Uses.of(rest, cs)}

type Placed is Data:
  Placed{new: List<&2, Sh.New>, uses: List<&2, Use>}

def Uses.first.go(us: List<&2, Use>, hit: Bool, j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match us hit:
    case _ True{}: Some{j}
    case Nil{} False{}: None{}
    case Con{Use{j2, ks}, rest} False{}: Uses.first.go(rest, Th.Names.has(ks, k), j2, k)

# the first def with the name k in it
def Uses.first(us: List<&2, Use>, +k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  Uses.first.go(us, False{}, Nil{}, k)

def Use.put(is_it: Bool, u: Use, ks: List<&2, List<&2, Word(8n)>>) -> Use:
  match is_it u:
    case True{} Use{j, js}:
      Use{j, List.append(&2, List<&2, Word(8n)>, ks, js)}
    case False{} u:
      u

def Uses.put(us: List<&2, Use>, +k: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Use>:
  match us:
    case Nil{}:
      Nil{}
    case Con{Use{+j, js}, rest}:
      Con{Use.put(Sd.Name.is_eq(j, k), Use{j, js}, ks), Uses.put(rest, k, ks)}

def Placed.put(at: Maybe<&2, List<&2, Word(8n)>>, k: List<&2, Word(8n)>, +T: Bk.Term, x: Placed) -> Placed:
  match at x:
    case None{} x:
      x
    case Some{+j} Placed{new, uses}:
      +k = k
      Placed{Con{Sh.New{Bk.Def{k, T, Bk.Term.Ref{k}, True{}}, j}, new}, Uses.put(uses, j, Y.Term.refs(T))}

def Placed.uses(x: Placed) -> List<&2, Use>:
  match x:
    case Placed{_, uses}:
      uses

# Each goal as a head, before the first def that names it, and in their order. One that nothing names is left out
def Goals.place(gs: List<&2, Bk.Def>, us: List<&2, Use>) -> Placed:
  match gs:
    case Nil{}:
      Placed{Nil{}, us}
    case Con{Bk.Def{+k, T, _, _}, rest}:
      +x = Goals.place(rest, us)
      Placed.put(Uses.first(Placed.uses(x), k), k, T, x)

def Goals.fit.go(gs: List<&2, Bk.Def>, seen: Bool, +s: Nm.Trie<Bool>) -> Bool:
  match gs seen:
    case _ True{}: False{}
    case Nil{} False{}: True{}
    case Con{Bk.Def{+k, _, _, _}, rest} False{}: Goals.fit.go(rest, Y.Marks.has(k, s), Y.Marks.put(k, s))

# the names are new, and no two are the same. s: the names that are there
def Goals.fit(gs: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  Goals.fit.go(gs, False{}, s)

def Placed.new(x: Placed) -> List<&2, Sh.New>:
  match x:
    case Placed{new, _}:
      new

def Goals.new.if(ok: Bool, gs: List<&2, Bk.Def>, x: Sh.Shelf, +cs: List<&2, Sl.Choice>) -> List<&2, Sh.New>:
  match ok:
    case True{}:
      +ks = Sh.Choices.names(cs)
      Placed.new(Goals.place(gs, Uses.of(Sh.Shelf.take(x, ks, V.Marks.of(ks)), cs)))
    case False{}:
      Nil{}

# the goals of the bodies cs, each one at its place in the book x
def Goals.new(gs: List<&2, Bk.Def>, x: Sh.Shelf, cs: List<&2, Sl.Choice>, names: Nm.Trie<Bool>) -> List<&2, Sh.New>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      +gs : List<&2, Bk.Def> = Con{g, rest}
      Goals.new.if(Goals.fit(gs, names), gs, x, cs)

# A try in its world
# ------------------

# all: the bodies. new: the goals. t: the world of the bodies, where x has the goals too. p: what the question rests on in
# it, and the goals. old: the defs of p that the core accepted before, and that rest on no hole. heads: the holes that are
# left in p, and the goals
type Trial is Data:
  Trial{all: List<&2, Sl.Choice>, new: List<&2, Sh.New>, t: V.Tried, p: V.Part, old: V.Part, heads: List<&2, List<&2, Word(8n)>>, step: Nat}

def Parts.plain.if(holed: Bool, p: V.Part, rest: List<&2, V.Part>) -> List<&2, V.Part>:
  match holed:
    case True{}:
      rest
    case False{}:
      Con{p, rest}

# the parts with no hole. They stay as they are in each world
def Parts.plain(ps: List<&2, V.Part>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, V.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Parts.plain.if(V.Part.meets(p, open), p, Parts.plain(rest, open))

def Trial.at(+t: V.Tried, +all: List<&2, Sl.Choice>, new: List<&2, Sh.New>, open: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>, +step: Nat) -> Trial:
  +new = new
  +goals = Sh.News.names(new)
  +p = V.Names.part(List.append(&2, List<&2, Word(8n)>, ks, goals), V.Tried.x(t))
  Trial{all, new, t, p, V.Part.known(step, V.Tried.parts(t), V.Tried.ones(t), p), Names.in(List.append(&2, List<&2, Word(8n)>, V.Names.left(open, Sh.Choices.names(all)), goals), p), step}

# t: the world that the book gives. Its book is not read again, and what is proven in it and rests on no hole stays
def Trial.with(+all: List<&2, Sl.Choice>, +new: List<&2, Sh.New>, +open: List<&2, List<&2, Word(8n)>>, t: V.Tried, ks: List<&2, List<&2, Word(8n)>>, step: Nat) -> Trial:
  match t:
    case V.Tried{world, x, parts, _, _, _, _}:
      Trial.at(V.Tried{V.World.with(open, world, all), Sh.Shelf.with(x, all, new), Parts.plain(parts, open), Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, all, new, open, ks, step)

def Trial.goals(+all: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, +t: V.Tried, ks: List<&2, List<&2, Word(8n)>>, step: Nat) -> Trial:
  Trial.with(all, Goals.new(goals, V.Tried.x(t), all, names), open, t, ks, step)

# the bodies cs win over the ones that stay
def Trial.of(cs: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, filled: List<&2, Sl.Choice>, +open: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, +t: V.Tried, ks: List<&2, List<&2, Word(8n)>>, step: Nat) -> Trial:
  +new = Choices.fresh(cs, open)
  Trial.goals(List.append(&2, Sl.Choice, new, Choices.left(filled, Sh.Choices.names(new))), goals, open, names, t, ks, step)

# one unit for each def that the core is asked for, as for a run
def Trial.price(x: Trial) -> U32:
  match x:
    case Trial{_, _, _, p, old, _, step}:
      U32.max(1, U32.add(V.Step.units(step), V.Part.units(p, old)))

# What the core says of a try
# ---------------------------

# found: the question is found in the world t. stays: the bodies stay, and did b. split: with the goals they did b.
# more: the core gave up at a body, so it gets more room. hints: what it refused
type Judged is Data:
  Judged.found{t: V.Tried}
  Judged.stays{all: List<&2, Sl.Choice>, b: V.Best, hints: List<&2, Sl.Hint>}
  Judged.split{b: V.Best}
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

def Opaque.fits(plain: Bool, ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>) -> Bool:
  match plain:
    case True{}: Sl.Defs.is_opaque(ds, k)
    case False{}: Bool.not(Sl.Defs.is_opaque(ds, k))

def Headed.fits(ok: Bool, plain: Bool, ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>) -> Bool:
  match ok:
    case True{}: Opaque.fits(plain, ds, k)
    case False{}: False{}

# The refusals. plain is right for the defs that are opaque as it says (Sl.Headed.book)
def Whys.headed(why: List<&2, V.Why>, +choices: List<&2, Sl.Choice>, +heads: List<&2, List<&2, Word(8n)>>, +plain: Bool, +ds: List<&2, Bk.Def>, rest: List<&2, Sl.Hint>) -> List<&2, Sl.Hint>:
  match why:
    case Nil{}:
      rest
    case Con{V.Why{_, +k, +b}, more}:
      Whys.headed(more, choices, heads, plain, ds,
        Headed.put(Headed.fits(Sl.Letter.refuses(Sd.Byte.to_u32(b)), plain, ds, k), choices, heads, k, b, rest))

def Whys.hints.if(fit: Bool, why: List<&2, V.Why>, choices: List<&2, Sl.Choice>, heads: List<&2, List<&2, Word(8n)>>, plain: Bool, ds: List<&2, Bk.Def>) -> List<&2, Sl.Hint>:
  match fit:
    case True{}:
      Whys.headed(why, choices, heads, plain, ds, Nil{})
    case False{}:
      Nil{}

# Of the defs ds. The choices that the hint lists are all bodies of holes in ds, but for the heads
def Whys.hints(why: List<&2, V.Why>, +heads: List<&2, List<&2, Word(8n)>>, plain: Bool, +ds: List<&2, Bk.Def>, +open: List<&2, List<&2, Word(8n)>>) -> List<&2, Sl.Hint>:
  +choices = V.Choices.of(ds, V.Names.left(open, heads))
  Whys.hints.if(Sl.Choices.fit(choices, open, Sl.Defs.names(ds)), why, choices, heads, plain, ds)

def Best.n(b: V.Best) -> U32:
  match b:
    case V.Best{n, _}:
      n

def Best.is_told(b: V.Best) -> Bool:
  match b:
    case V.Best{_, h}:
      Maybe.is_some(&2, Sl.Hint, h)

def Partial.of(i: S.Instance, +all: List<&2, Sl.Choice>, +new: List<&2, Sh.New>) -> Sl.Hint:
  match all new:
    case Nil{} Nil{}:
      Sl.Hint.partial{Nil{}, i}
    case _ _:
      Sl.Hint.partial{Sh.Choices.names(all), V.Instance.with(i, all, new)}

# whole: the core accepted all but the goals
def Best.of(whole: Bool, n: U32, i: S.Instance, all: List<&2, Sl.Choice>, new: List<&2, Sh.New>) -> V.Best:
  match whole:
    case True{}:
      V.Best{n, Some{Partial.of(i, all, new)}}
    case False{}:
      V.Best{n, None{}}

# more: larger sizes can help
def Judged.if(better: Bool, j: Unit -> Judged, more: Bool, hints: List<&2, Sl.Hint>) -> Judged:
  match better:
    case True{}:
      j(Unit{})
    case False{}:
      Judged.none(more, hints)

def Whys.count(why: List<&2, V.Why>, heads: List<&2, List<&2, Word(8n)>>) -> U32:
  U32.from_nat(Nat.add(List.length(&2, V.Why, why), List.length(&2, List<&2, Word(8n)>, heads)))

def Step.more(step: Nat, why: List<&2, V.Why>, bodies: Nm.Trie<Bool>) -> Bool:
  Bool.and(Bool.not(Nat.is_le(2n, step)), V.Whys.gave_up(why, bodies))

# Bodies that are accepted stay when fewer defs are missing than before. When a partial result was told, it takes one to
# win over it
def Judged.heads.of(+why: List<&2, V.Why>, +sure: Bool, heads: List<&2, List<&2, Word(8n)>>, +all: List<&2, Sl.Choice>, hints: List<&2, Sl.Hint>, step: Nat, i: S.Instance, +was: V.Best) -> Judged:
  +n = Whys.count(why, heads)
  +whole = Bool.and(sure, Whys.none(why))
  +bodies = V.Marks.of(Sh.Choices.names(all))
  +hints = hints
  +i = i
  Judged.if(
    Bool.and(Bool.and(sure, Bool.not(V.Whys.meet(why, bodies))), Bool.and(U32.is_lt(n, Best.n(was)), Bool.or(whole, Bool.not(Best.is_told(was))))),
    u => Judged.stays{all, Best.of(whole, n, i, all, Nil{}), hints}, Step.more(step, why, bodies), hints)

def Judged.heads(h: V.Heard, +heads: List<&2, List<&2, Word(8n)>>, all: List<&2, Sl.Choice>, plain: Bool, ds: List<&2, Bk.Def>, step: Nat, +i: S.Instance, was: V.Best) -> Judged:
  match h:
    case V.Heard{why, sure}:
      +why = Whys.out(why, heads)
      Judged.heads.of(why, sure, heads, all, Whys.hints(why, heads, plain, ds, Sl.Instance.open(i)), step, i, was)

# typed: each goal has a type
def Judged.split.if(typed: Bool, b: V.Best) -> Judged:
  match typed:
    case True{}:
      Judged.split{b}
    case False{}:
      Judged.refused{Nil{}}

# With goals: only a partial result counts. typed: whether each goal has a type. It is asked when all else is accepted
def Judged.goals.of(+why: List<&2, V.Why>, sure: Bool, heads: List<&2, List<&2, Word(8n)>>, +all: List<&2, Sl.Choice>, +new: List<&2, Sh.New>, typed: Unit -> Bool, step: Nat, +i: S.Instance, was: V.Best) -> Judged:
  +n = Whys.count(why, heads)
  Judged.if(Bool.and(sure, Bool.and(Whys.none(why), U32.is_le(n, Best.n(was)))), u => Judged.split.if(typed(u), Best.of(True{}, n, i, all, new)),
    Step.more(step, why, V.Marks.of(Sh.Choices.names(all))), Nil{})

def Judged.goals(h: V.Heard, +heads: List<&2, List<&2, Word(8n)>>, all: List<&2, Sl.Choice>, new: List<&2, Sh.New>, typed: Unit -> Bool, step: Nat, i: S.Instance, was: V.Best) -> Judged:
  match h:
    case V.Heard{why, sure}:
      Judged.goals.of(Whys.out(why, heads), sure, heads, all, new, typed, step, i, was)

def Choices.opaque(cs: List<&2, Sl.Choice>, ds: List<&2, Bk.Def>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{Sl.Choice{k, _}, _}:
      Sl.Defs.is_opaque(ds, k)

def Core.sized(step: Nat, +ds: List<&2, Bk.Def>, old: V.Part) -> V.Heard:
  V.Part.heard(V.Sizes.of(step, ds), ds, old)

def Names.longest(ks: List<&2, List<&2, Word(8n)>>) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{k, rest}:
      V.Name.longer(k, Names.longest(rest))

# The type of a goal
# ------------------
#
# T is a type when the core accepts the def `k : Type = T` behind the defs that it accepted. Each goal gets a run of its
# own with this one def more, so the answer says nothing of the other goals.

def Goal.type(k: List<&2, Word(8n)>, T: Bk.Term) -> Bk.Def:
  Bk.Def{k, Th.Term.T1(), T, False{}}

def Letter.is_one(b: Maybe<&2, Word(8n)>) -> Bool:
  match b:
    case Some{b}:
      V.Byte.is_one(b)
    case None{}:
      False{}

# the core of the sizes n accepts d behind the defs ds. It is asked for d alone
def Core.takes(n: Sl.Sizes, +ds: List<&2, Bk.Def>, d: Bk.Def) -> Bool:
  +j = List.length(&2, Bk.Def, ds)
  Bool.and(V.Index.fits(j),
    Letter.is_one(L.Bytes.at(L.Reply.bytes(C.Core.run(L.Command.ask(U32.from_nat(j), 1), V.Core.book(n, List.append(&2, Bk.Def, ds, Con{d, Nil{}}), C.Core.first()))), 12n)))

def Goals.typed.if(ok: Bool, rest: Unit -> Bool) -> Bool:
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

def Goals.typed(new: List<&2, Sh.New>, +n: Sl.Sizes, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Bool:
  match new:
    case Nil{}:
      True{}
    case Con{Sh.New{Bk.Def{_, T, _, _}, _}, rest}:
      Goals.typed.if(Core.takes(n, ds, Goal.type(k, T)), u => Goals.typed(rest, n, ds, k))

# a name that no def of the instance has, and no goal
def Goals.free(i: S.Instance, new: List<&2, Sh.New>) -> List<&2, Word(8n)>:
  V.Name.of(1n+Names.longest(List.append(&2, List<&2, Word(8n)>, Sl.Defs.names(Sl.Instance.book(i)), Sh.News.names(new))))

# stay, split: what the best bodies did
def Trial.judge(x: Trial, +ks: List<&2, List<&2, Word(8n)>>, +i: S.Instance, stay: V.Best, split: V.Best) -> Judged:
  match x:
    case Trial{_, Nil{}, +t, p, _, Nil{}, step}:
      Judged.world(V.Tried.run(V.Job.of(ks, step, i, V.Tried.x(t), V.Tried.parts(t), V.Tried.ones(t)), t), ks, p, Sl.Instance.open(i))
    case Trial{+all, Nil{}, t, p, old, Con{+h, +hs}, +step}:
      +ds = V.Part.book(p, V.Tried.x(t))
      +plain = Choices.opaque(all, ds)
      Judged.heads(Core.sized(step, Sl.Defs.headed(ds, Con{h, hs}, plain), old), Con{h, hs}, all, plain, ds, step, i, stay)
    case Trial{+all, Con{+g, +gs}, t, p, old, +heads, +step}:
      +ds = V.Part.book(p, V.Tried.x(t))
      +hd = Sl.Defs.headed(ds, heads, Choices.opaque(all, ds))
      Judged.goals(Core.sized(step, hd, old), heads, all, Con{g, gs}, u => Goals.typed(Con{g, gs}, V.Sizes.of(step, hd), hd, Goals.free(i, Con{g, gs})), step, i, split)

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

# the turn after a try. The first try has no bodies: it says what the core refuses while the holes are open
def Judged.turn(j: Judged, t: V.Turn, +cs: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, step: Nat) -> V.Turn:
  match j t:
    case Judged.stays{all, b, new} V.Turn{ks, _, _, m, left, hints, _, _, split}:
      V.Turn{ks, all, 0, m, left, Hints.kept(cs, hints, new), 0, b, split}
    case Judged.split{b} V.Turn{ks, filled, n, m, left, hints, _, stay, _}:
      V.Turn{ks, filled, n, m, left, hints, 0, stay, b}
    case Judged.more{} V.Turn{ks, filled, n, m, left, hints, _, stay, split}:
      V.Turn{ks, filled, n, m, Con{V.Try{cs, goals, 1n+step}, left}, hints, 0, stay, split}
    case Judged.refused{new} V.Turn{ks, filled, n, m, left, hints, _, stay, split}:
      V.Turn{ks, filled, n, m, left, List.append(&2, Sl.Hint, hints, new), 0, stay, split}
    case Judged.found{_} t:
      t

def Turn.ks(t: V.Turn) -> List<&2, List<&2, Word(8n)>>:
  match t:
    case V.Turn{ks, _, _, _, _, _, _, _, _}:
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

def Best.none() -> V.Best:
  V.Best{4294967295, None{}}

# the turn of the names, or a new one, whose first try has no bodies
def Turns.get(ts: List<&2, V.Turn>, +ks: List<&2, List<&2, Word(8n)>>) -> V.Turn:
  match ts:
    case Nil{}:
      V.Turn{ks, Nil{}, 0, 0, [V.Try{Nil{}, Nil{}, 0n}], Nil{}, 0, Best.none(), Best.none()}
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

# The question rests on a hole and no world so far has answered it.
def Ask.pending(ts: List<&2, V.Tried>, open: Bool, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ts open:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{t, rest} True{}:
      Ask.pending(rest, Bool.not(V.Tried.has(t, ks)), ks)

# A repeated def could give a hole two bodies. Check the question's dependencies only if the book has repeats.
def Ask.is_open(pending: Bool, once: Bool, ks: List<&2, List<&2, Word(8n)>>, names: Nm.Trie<Bool>, t: V.Tried) -> Bool:
  match pending once:
    case False{} _:
      False{}
    case True{} True{}:
      True{}
    case True{} False{}:
      V.Names.are_once(V.Part.ks(V.Names.part(ks, V.Tried.x(t))), names)

# not found, and a search can help
def Ask.wants(ask: V.Ask, names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, once: Bool, +t: V.Tried, more: List<&2, V.Tried>, rest: List<&2, List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match ask:
    case V.Ask.goals{+ks}:
      pending = Ask.pending(Con{t, more}, Y.Names.meet(ks, over), ks)
      Asks.put(Ask.is_open(pending, once, ks, names, t), ks, rest)
    case _:
      rest

def Asks.of(qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +once: Bool, +t: V.Tried, +more: List<&2, V.Tried>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      Ask.wants(V.Question.ask(q, names), names, over, once, t, more, Asks.of(rest, names, over, once, t, more))

# whole: each hole has a def
def Asks.if(whole: Bool, i: S.Instance, qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, over: Nm.Trie<Bool>, t: V.Tried, more: List<&2, V.Tried>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match whole i:
    case True{} S.Instance{ds, Con{_, _}}:
      Asks.of(qs, names, over, V.Names.are_once(Sl.Defs.names(ds), names), t, more)
    case _ _:
      Nil{}

# the names of the questions that the search is for. A book with no hole is not looked at
def Compiled.asks(c: V.Compiled, qs: List<&2, S.Question>) -> List<&2, List<&2, List<&2, Word(8n)>>>:
  match c:
    case V.Compiled{i, names, _, whole, over, t, more, _}:
      Asks.if(whole, i, qs, names, over, t, more)

# how many turns the proposer had for the question, since the last bodies that stayed
def Turn.n(t: V.Turn) -> U32:
  match t:
    case V.Turn{_, Con{_, _}, n, m, _, _, _, _, _}:
      U32.add(n, m)
    case V.Turn{_, Nil{}, _, m, _, _, _, _, _}:
      m

def Turn.is_live(t: V.Turn) -> Bool:
  match t:
    case V.Turn{_, _, _, _, Con{_, _}, _, _, _, _}:
      True{}
    case V.Turn{_, Con{_, _}, n, m, Nil{}, _, _, _, _}:
      Bool.or(U32.is_le(n, LAST()), U32.is_le(m, LAST()))
    case V.Turn{_, Nil{}, _, m, Nil{}, _, _, _, _}:
      U32.is_le(m, LAST())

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
    case V.Compiled{i, names, bad, whole, over, at, more, turns}:
      V.Compiled{i, names, bad, whole, over, at, more, Turns.put(turns, t)}

# The world t comes last, so that what was found before stays the answer. The turn of the question is over
def Compiled.found(c: V.Compiled, t: V.Tried, ks: List<&2, List<&2, Word(8n)>>) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, over, at, more, turns}:
      V.Compiled{i, names, bad, whole, over, at, List.append(&2, V.Tried, more, [t]), Turns.put(turns, V.Turn{ks, Nil{}, 0, U32.inc(LAST()), Nil{}, Nil{}, 0, Best.none(), Best.none()})}

def Compiled.judged(j: Judged, c: V.Compiled, +t: V.Turn, cs: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, step: Nat) -> V.Compiled:
  match j:
    case Judged.found{world}:
      Compiled.found(c, world, Turn.ks(t))
    case j:
      Compiled.with(c, Judged.turn(j, t, cs, goals, step))

def Turn.pay(t: V.Turn, units: U32) -> V.Turn:
  match t:
    case V.Turn{ks, filled, n, m, left, hints, paid, stay, split}:
      V.Turn{ks, filled, n, m, left, hints, U32.add(paid, units), stay, split}

# The step is done when all of it is paid. What is paid before stays in the turn
def Next.pay(enough: Bool, c: V.Compiled, t: V.Turn, need: U32, fuel: U32, act: V.Compiled -> V.Turn -> U32 -> Next) -> Next:
  match enough:
    case True{}:
      act(c, t, U32.sub(fuel, need))
    case False{}:
      Next.wait{Compiled.with(c, Turn.pay(t, fuel))}

# what is left of the price, of which there is always one unit, so that each step costs something
def U32.less(+a: U32, +b: U32) -> U32:
  U32.max(1, U32.sub(U32.max(a, b), b))

def Turn.paid(t: V.Turn) -> U32:
  match t:
    case V.Turn{_, _, _, _, _, _, paid, _, _}:
      paid

def Next.act(+need: U32, c: V.Compiled, t: V.Turn, +fuel: U32, act: V.Compiled -> V.Turn -> U32 -> Next) -> Next:
  Next.pay(U32.is_le(need, fuel), c, t, need, fuel, act)

def Turn.rest(t: V.Turn, left: List<&2, V.Try>) -> V.Turn:
  match t:
    case V.Turn{ks, filled, n, m, _, hints, paid, stay, split}:
      V.Turn{ks, filled, n, m, left, hints, paid, stay, split}

def Turn.stay(t: V.Turn) -> V.Best:
  match t:
    case V.Turn{_, _, _, _, _, _, _, stay, _}:
      stay

def Turn.split(t: V.Turn) -> V.Best:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, split}:
      split

def Compiled.tried(x: Trial, c: V.Compiled, +t: V.Turn, +cs: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, +step: Nat, rest: List<&2, V.Try>, i: S.Instance) -> V.Compiled:
  Compiled.judged(Trial.judge(x, Turn.ks(t), i, Turn.stay(t), Turn.split(t)), c, Turn.rest(t, rest), cs, goals, step)

def Next.try(+x: Trial, cs: List<&2, Sl.Choice>, goals: List<&2, Bk.Def>, step: Nat, rest: List<&2, V.Try>, c: V.Compiled, +t: V.Turn, i: S.Instance, fuel: U32) -> Next:
  Next.act(U32.less(Trial.price(x), Turn.paid(t)), c, t, fuel, c => t => fuel => Next.went{Compiled.tried(x, c, t, cs, goals, step, rest, i), fuel})

def Compiled.trial(c: V.Compiled, x: V.Try, filled: List<&2, Sl.Choice>, ks: List<&2, List<&2, Word(8n)>>) -> Trial:
  match c x:
    case V.Compiled{i, names, _, _, _, t, _, _} V.Try{cs, goals, step}:
      Trial.of(cs, goals, filled, Sl.Instance.open(i), names, t, ks, step)

# The proposer has turns with the bodies that stay, and turns with none: a body that stays can be the wrong one for the
# other holes, so it is a help and no more
def Turn.is_kept(t: V.Turn) -> Bool:
  match t:
    case V.Turn{_, Con{_, _}, n, m, _, _, _, _, _}:
      U32.is_le(n, m)
    case V.Turn{_, Nil{}, _, _, _, _, _, _, _}:
      False{}

# the bodies of the next turn, and how many there were with them
type With is Data:
  With{filled: List<&2, Sl.Choice>, n: U32}

def Turn.with(kept: Bool, t: V.Turn) -> With:
  match kept t:
    case True{} V.Turn{_, filled, n, _, _, _, _, _, _}:
      With{filled, n}
    case False{} V.Turn{_, _, _, m, _, _, _, _, _}:
      With{Nil{}, m}

def With.n(w: With) -> U32:
  match w:
    case With{_, n}:
      n

# x: the shelf of the book with the bodies
def Order.of(+ks: List<&2, List<&2, Word(8n)>>, w: With, +i: S.Instance, x: Sh.Shelf) -> Order:
  match w:
    case With{+filled, n}:
      +left = V.Names.left(Sl.Instance.open(i), Sh.Choices.names(filled))
      Order{ks, filled, Names.in(left, V.Names.part(ks, Sh.Shelf.with(x, filled, Nil{}))), n, Sl.Defs.headed(Sh.Defs.with(Sl.Instance.book(i), filled, Nil{}), left, False{})}

def Turn.order(+t: V.Turn, c: V.Compiled) -> Order:
  match c:
    case V.Compiled{i, _, _, _, _, at, _, _}:
      Order.of(Turn.ks(t), Turn.with(Turn.is_kept(t), t), i, V.Tried.x(at))

def Next.asked(+c: V.Compiled, t: V.Turn, fuel: U32) -> Next:
  Next.ask{c, fuel, Turn.order(t, c)}

def Turn.left(t: V.Turn) -> List<&2, V.Try>:
  match t:
    case V.Turn{_, _, _, _, left, _, _, _, _}:
      left

def Turn.filled(t: V.Turn) -> List<&2, Sl.Choice>:
  match t:
    case V.Turn{_, filled, _, _, _, _, _, _, _}:
      filled

def Next.left(left: List<&2, V.Try>, +t: V.Turn, +c: V.Compiled, fuel: U32, price: U32 -> U32) -> Next:
  match left:
    case Con{V.Try{+cs, +goals, +step}, rest}:
      Next.try(Compiled.trial(c, V.Try{cs, goals, step}, Turn.filled(t), Turn.ks(t)), cs, goals, step, rest, c, t, V.Compiled.i(c), fuel)
    case Nil{}:
      Next.act(U32.less(U32.max(1, price(With.n(Turn.with(Turn.is_kept(t), t)))), Turn.paid(t)), c, t, fuel, c => t => fuel => Next.asked(c, t, fuel))

# price: what the proposer costs in this turn
def Next.turn(+t: V.Turn, c: V.Compiled, fuel: U32, price: U32 -> U32) -> Next:
  Next.left(Turn.left(t), t, c, fuel, price)

def Next.of(t: Maybe<&2, V.Turn>, c: V.Compiled, fuel: U32, price: U32 -> U32) -> Next:
  match t:
    case None{}:
      Next.done{}
    case Some{t}:
      Next.turn(t, c, fuel, price)

def Compiled.turns(c: V.Compiled) -> List<&2, V.Turn>:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, turns}:
      turns

# asks: the questions of the batch that the search is for (Compiled.asks).
def Compiled.turn(+c: V.Compiled, asks: List<&2, List<&2, List<&2, Word(8n)>>>, fuel: U32, price: U32 -> U32) -> Next:
  Next.of(Turns.pick(asks, Compiled.turns(c)), c, fuel, price)

def Tries.of(ps: List<&2, Pr.Proposal>) -> List<&2, V.Try>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Pr.Proposal.fill{Con{c, cs}, goals}, rest}:
      Con{V.Try{Con{c, cs}, goals, 0n}, Tries.of(rest)}
    case Con{Pr.Proposal.cut{Con{c, cs}, _}, rest}:
      Con{V.Try{Con{c, cs}, Nil{}, 0n}, Tries.of(rest)}
    case Con{_, rest}:
      Tries.of(rest)

def Turn.give(kept: Bool, t: V.Turn, ps: List<&2, Pr.Proposal>) -> V.Turn:
  match kept t:
    case True{} V.Turn{ks, filled, n, m, left, hints, _, stay, split}:
      V.Turn{ks, filled, U32.inc(n), m, List.append(&2, V.Try, left, Tries.of(ps)), hints, 0, stay, split}
    case False{} V.Turn{ks, filled, n, m, left, hints, _, stay, split}:
      V.Turn{ks, filled, n, U32.inc(m), List.append(&2, V.Try, left, Tries.of(ps)), hints, 0, stay, split}

# what a proposer said for the names, which may be anything. A cut is a try too: only the core refuses a body
def Compiled.give(+c: V.Compiled, ks: List<&2, List<&2, Word(8n)>>, ps: List<&2, Pr.Proposal>) -> V.Compiled:
  +t = Turns.get(Compiled.turns(c), ks)
  Compiled.with(c, Turn.give(Turn.is_kept(t), t, ps))
