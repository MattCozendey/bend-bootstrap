import Base
import ./Session/Demand/trace.bend as Tr
import ./Session/Demand/inspect.bend as In
import ./Theory/suggest.bend as Sg
import ./Compiler/Facts/impl.bend as Fx
import ./front.bend as F
import ./Shared/shared.bend as Sd
import ./Front/Text/impl.bend as X
import ./Front/Load/impl.bend as L
import ./Front/Parse/state.bend as P
import ./Front/Gate/impl.bend as G
import ./Front/Gate/ask.bend as A

# A session over sources. The checking bundle comes first and the module bundle
# second. Only the latter has the host implementations. An edit applies to both.
type Live is Type:
  Do{r: X.Bytes, k: X.Bytes -> Live}
  End{}

type Sources is Data:
  Sources{book: L.Kept, program: L.Kept}

type Answer is Data:
  Answer{next: Sources, reply: X.Bytes}

type Last is Data:
  Last.none{}
  Last.search{cursor: Sg.Search}
  Last.hit{query: X.Bytes, reply: X.Bytes}

def Check.left(ks: A.Names()) -> X.Bytes:
  match ks:
    case Nil{}:
      X.Bytes.of("ok")
    case Con{k, _}:
      G.Error.of(X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds")))

# Exactly the question of the front's B command. No book is sent back after a check.
def Check.written(w: G.Written) -> X.Bytes:
  match w:
    case G.Written.book{ds}:
      Check.left(A.Book.left(ds))
    case G.Written.refused{why}:
      G.Error.of(why)
    case G.Written.short{_}:
      G.Error.of(X.Bytes.of("expected a full book"))

def Check.of(r: L.Res) -> X.Bytes:
  Check.written(F.Program.write(r, False{}, True{}, False{}))

def Check.present(has: Bool, r: L.Res) -> X.Bytes:
  match has:
    case True{}:
      Check.of(r)
    case False{}:
      G.Error.of(X.Bytes.of("unknown declaration"))

# An unknown root can give an empty reach. A successful check of that reach
# cannot be an answer to a request for the missing def.
def Check.root(r: L.Res, name: X.Bytes) -> X.Bytes:
  match r:
    case L.Res.ok{+l}:
      Check.present(P.World.has(L.Load.program(l), False{}, name), L.Res.ok{l})
    case L.Res.bad{path, at, why}:
      Check.of(L.Res.bad{path, at, why})

def Check.asked(a: L.Asked, name: X.Bytes, program: L.Kept) -> Answer:
  match a:
    case L.Asked{k, r}:
      Answer{Sources{k, program}, Check.root(r, name)}

def Check.file(f: L.Files, path: X.Bytes) -> X.Bytes:
  match f:
    case L.Files{_, all, fixes}:
      Check.of(L.Load.first(L.Files{path, all, fixes}, L.Ix.none{}))

def Compile.asked(a: L.Asked, book: L.Kept) -> Answer:
  match a:
    case L.Asked{k, r}:
      Answer{Sources{book, k}, G.Module.of(F.Program.write(r, True{}, True{}, False{}), True{})}

def Why.asked(a: L.Asked, book: L.Kept, goal: X.Bytes) -> Answer:
  match a:
    case L.Asked{k, r}:
      Answer{Sources{book, k}, Tr.Path.of(F.Program.write(r, True{}, True{}, False{}), goal)}

def Answer.pick(c: Bool, yes: Unit -> Answer, no: Unit -> Answer) -> Answer:
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def Sources.edit(m: Maybe<&2, Sigma<&2, &2, X.Bytes, _ => X.Bytes>>, book: L.Kept, program: L.Kept) -> Answer:
  match m:
    case Some{(+path, +bs)}:
      Answer{Sources{L.Kept.edit(book, path, bs), L.Kept.edit(program, path, bs)}, X.Bytes.of("edited")}
    case None{}:
      Answer{Sources{book, program}, G.Error.of(X.Bytes.of("expected a path, a zero byte and the new text"))}

# A checks the entry and its imports. F checks the file of the path p as
# entry. C checks a declaration and its dependencies. M compiles main.
def Request.run(+c: U32, +p: X.Bytes, s: Sources) -> Answer:
  match s:
    case Sources{+book, +program}:
      Answer.pick(U32.is_eq(c, 87), u => Why.asked(L.Front.ask(program, [X.Bytes.of("main")]), book, p), u =>
      Answer.pick(U32.is_eq(c, 85), u => Answer{Sources{book, program}, Tr.Users.book(F.Program.write(L.Load.first(L.Kept.f(book), L.Ix.none{}), False{}, True{}, False{}), p)}, u =>
      Answer.pick(U32.is_eq(c, 72), u => Answer{Sources{book, program}, In.Holes.show(In.Inspect.run(64n, book, p))}, u =>
      Answer.pick(U32.is_eq(c, 68), u => Answer{Sources{book, program}, In.Holes.show(In.Inspect.run(0n, book, p))}, u =>
      Answer.pick(U32.is_eq(c, 65), u => Answer{Sources{book, program}, Check.of(L.Load.first(L.Kept.f(book), L.Ix.none{}))}, u =>
      Answer.pick(U32.is_eq(c, 70), u => Answer{Sources{book, program}, Check.file(L.Kept.f(book), p)}, u =>
      Answer.pick(U32.is_eq(c, 67), u => Check.asked(L.Front.ask(book, [p]), p, program), u =>
      Answer.pick(U32.is_eq(c, 77), u => Compile.asked(L.Front.ask(program, [X.Bytes.of("main")]), book), u =>
      Answer{Sources{book, program}, G.Error.of(X.Bytes.of("unknown request"))}))))))))

def Request.reuse(last: Last, +q: X.Bytes, +c: U32, +p: X.Bytes, +s: Sources) -> Answer:
  match last:
    case Last.none{}:
      Request.run(c, p, s)
    case Last.search{_}:
      Request.run(c, p, s)
    case Last.hit{key, r}:
      Answer.pick(Sd.Name.is_eq(key, q), u => Answer{s, r}, u => Request.run(c, p, s))

def Turn.of(a: Answer, +q: X.Bytes, edit: Bool, go: Sources -> Last -> X.Bytes -> Live) -> Live:
  match a edit:
    case Answer{s, r} True{}:
      Do{r, go(s, Last.none{})}
    case Answer{s, +r} False{}:
      Do{r, go(s, Last.hit{q, r})}

# Only a resume refers to the previous search. Editing, starting over or
# asking another question drops its cursor. No suggestion changes the book.
type Page is Data:
  Page{reply: X.Bytes, next: Last}

def Page.of(s: Sg.Search) -> Page:
  match s:
    case Sg.Search{_, Nil{}, done, _}:
      Page{X.Bytes.cat(X.Bytes.of("done\n"), Sg.Offers.put(List.reverse(&2, Sg.Offer, done))), Last.none{}}
    case Sg.Search{t, Con{o, rest}, +done, tried}:
      Page{X.Bytes.cat(X.Bytes.of("more\n"), Sg.Offers.put(List.reverse(&2, Sg.Offer, done))), Last.search{Sg.Search{t, Con{o, rest}, done, tried}}}

def Page.start(w: G.Written, +root: X.Bytes, n: Nat) -> Page:
  match w:
    case G.Written.book{+ds}:
      Page.of(Sg.Search.resume(n, Sg.Search.start(ds, Fx.Defs.of(ds), root)))
    case G.Written.refused{why}:
      Page{G.Error.of(why), Last.none{}}
    case G.Written.short{_}:
      Page{G.Error.of(X.Bytes.of("expected a full book")), Last.none{}}

def Page.read(start: Bool, p: X.Bytes, last: Last, book: L.Kept) -> Page:
  match start p last:
    case True{} Con{+b, root} _:
      Page.start(F.Program.write(L.Load.first(L.Kept.f(book), L.Ix.none{}), False{}, True{}, False{}), Sg.Root.of(root), U32.to_nat(Sd.Byte.to_u32(b)))
    case False{} Con{+b, Nil{}} Last.search{cursor}:
      Page.of(Sg.Search.resume(U32.to_nat(Sd.Byte.to_u32(b)), cursor))
    case _ _ _:
      Page{G.Error.of(X.Bytes.of("expected fuel and a pending search")), Last.none{}}

def Page.send(page: Page, s: Sources, go: Sources -> Last -> X.Bytes -> Live) -> Live:
  match page:
    case Page{r, next}:
      Do{r, go(s, next)}

def Dispatch(search: Bool, +c: U32, +b: Word(8n), +p: X.Bytes, +book: L.Kept, +program: L.Kept, last: Last, go: Sources -> Last -> X.Bytes -> Live) -> Live:
  match search:
    case True{}:
      Page.send(Page.read(U32.is_eq(c, 83), p, last, book), Sources{book, program}, go)
    case False{}:
      +q : X.Bytes = Con{b, p}
      +edit = U32.is_eq(c, 69)
      Turn.of(Answer.pick(edit, u => Sources.edit(X.Bytes.split(p, 0), book, program), u => Request.reuse(last, q, c, p, Sources{book, program})),
        q, edit, go)

def Session.go(n: Nat, s: Sources, last: Last, q: X.Bytes) -> Live:
  match n s q:
    case 1n+m Sources{+book, +program} Con{+b, +p}:
      +c = Sd.Byte.to_u32(b)
      Dispatch(Bool.or(U32.is_eq(c, 83), U32.is_eq(c, 82)), c, b, p, book, program, last,
        next => prev => r => Session.go(m, next, prev, r))
    case _ _ _:
      End{}

def main(files: X.Bytes) -> Live:
  +k = L.Kept.first(files)
  Do{X.Bytes.of("module sources"), more =>
    Do{X.Bytes.of("ready"), q => Session.go(1000000000n, Sources{k, L.Kept.first(more)}, Last.none{}, q)}}
