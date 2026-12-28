import Base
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
      Answer.pick(U32.is_eq(c, 65), u => Answer{Sources{book, program}, Check.of(L.Load.first(L.Kept.f(book), L.Ix.none{}))}, u =>
      Answer.pick(U32.is_eq(c, 70), u => Answer{Sources{book, program}, Check.file(L.Kept.f(book), p)}, u =>
      Answer.pick(U32.is_eq(c, 67), u => Check.asked(L.Front.ask(book, [p]), p, program), u =>
      Answer.pick(U32.is_eq(c, 77), u => Compile.asked(L.Front.ask(program, [X.Bytes.of("main")]), book), u =>
      Answer{Sources{book, program}, G.Error.of(X.Bytes.of("unknown request"))}))))

def Request.reuse(last: Last, +q: X.Bytes, +c: U32, +p: X.Bytes, +s: Sources) -> Answer:
  match last:
    case Last.none{}:
      Request.run(c, p, s)
    case Last.hit{key, r}:
      Answer.pick(Sd.Name.is_eq(key, q), u => Answer{s, r}, u => Request.run(c, p, s))

def Turn.of(a: Answer, +q: X.Bytes, edit: Bool, go: Sources -> Last -> X.Bytes -> Live) -> Live:
  match a edit:
    case Answer{s, r} True{}:
      Do{r, go(s, Last.none{})}
    case Answer{s, +r} False{}:
      Do{r, go(s, Last.hit{q, r})}

def Session.go(n: Nat, +s: Sources, last: Last, q: X.Bytes) -> Live:
  match n s q:
    case 1n+m Sources{+book, +program} Con{+b, +p}:
      +c = Sd.Byte.to_u32(b)
      +q : X.Bytes = Con{b, p}
      +edit = U32.is_eq(c, 69)
      Turn.of(Answer.pick(edit, u => Sources.edit(X.Bytes.split(p, 0), book, program), u => Request.reuse(last, q, c, p, Sources{book, program})),
        q, edit, next => prev => r => Session.go(m, next, prev, r))
    case _ _ _:
      End{}

def main(files: X.Bytes) -> Live:
  +k = L.Kept.first(files)
  Do{X.Bytes.of("module sources"), more =>
    Do{X.Bytes.of("ready"), q => Session.go(1000000000n, Sources{k, L.Kept.first(more)}, Last.none{}, q)}}
