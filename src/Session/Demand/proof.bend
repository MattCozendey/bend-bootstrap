import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/suggest.bend as Sg
import ../../Compiler/Names/impl.bend as Nm
import ../../demand.bend as D
import ../../front.bend as F
import ../../Front/Gate/impl.bend as G
import ../../Front/Text/impl.bend as X
import ../../Front/Load/impl.bend as L
import ../../Front/Load/spec.bend as S
import ../../Front/Load/proofs.bend as P

# The answer delivered by the gate, including a refusal.
def Reply(a: D.Answer) -> X.Bytes:
  match a:
    case D.Answer{_, r}:
      r

def Asked.check(a: L.Asked, +name: X.Bytes, -program: L.Kept) ->
  {Reply(D.Check.asked(a, name, program)) == D.Check.root(L.Asked.r(a), name) : X.Bytes}:
  match a:
    case L.Asked{k, r}:
      {==}

def Asked.compile(a: L.Asked, -book: L.Kept) ->
  {Reply(D.Compile.asked(a, book)) == G.Module.of(F.Program.write(L.Asked.r(a), True{}, True{}, False{}), True{}) : X.Bytes}:
  match a:
    case L.Asked{k, r}:
      {==}

# A declaration request uses the same solver question as a fresh front for the given root.
def check_fresh(+book: L.Kept, -program: L.Kept, +name: X.Bytes, g: S.Kept.Good(book)) ->
  {Reply(D.Check.asked(L.Front.ask(book, [name]), name, program)) == D.Check.root(L.Fresh(L.Kept.f(book), [name]), name) : X.Bytes}:
  +a = L.Front.ask(book, [name])
  Equal.trans(X.Bytes, Reply(D.Check.asked(a, name, program)), D.Check.root(L.Asked.r(a), name), D.Check.root(L.Fresh(L.Kept.f(book), [name]), name),
    Asked.check(a, name, program), Equal.cong(L.Res, X.Bytes, r => D.Check.root(r, name), L.Asked.r(a), L.Fresh(L.Kept.f(book), [name]),
      Pair.fst({L.Asked.r(a) == L.Fresh(L.Kept.f(book), [name]) : L.Res}, S.Kept.Good(L.Asked.k(a)), S.kept_asks_as_fresh(book, [name], g))))

# A module request runs the module gate on precisely the fresh reach of main.
def compile_fresh(-book: L.Kept, +program: L.Kept, g: S.Kept.Good(program)) ->
  {Reply(D.Compile.asked(L.Front.ask(program, [X.Bytes.of("main")]), book)) ==
    G.Module.of(F.Program.write(L.Fresh(L.Kept.f(program), [X.Bytes.of("main")]), True{}, True{}, False{}), True{}) : X.Bytes}:
  +roots : List<&2, X.Bytes> = [X.Bytes.of("main")]
  +a = L.Front.ask(program, roots)
  Equal.trans(X.Bytes, Reply(D.Compile.asked(a, book)), G.Module.of(F.Program.write(L.Asked.r(a), True{}, True{}, False{}), True{}),
    G.Module.of(F.Program.write(L.Fresh(L.Kept.f(program), roots), True{}, True{}, False{}), True{}), Asked.compile(a, book),
    Equal.cong(L.Res, X.Bytes, r => G.Module.of(F.Program.write(r, True{}, True{}, False{}), True{}), L.Asked.r(a), L.Fresh(L.Kept.f(program), roots),
      Pair.fst({L.Asked.r(a) == L.Fresh(L.Kept.f(program), roots) : L.Res}, S.Kept.Good(L.Asked.k(a)), S.kept_asks_as_fresh(program, roots, g))))

def Ready(a: D.Answer) -> Type:
  match a:
    case D.Answer{D.Sources{book, program}, _}:
      S.Kept.Good(book) & S.Kept.Good(program)

# The same edit is applied to the checking files and the module files.
def edit_good(+book: L.Kept, +program: L.Kept, +path: X.Bytes, +bs: X.Bytes, g: S.Kept.Good(book), h: S.Kept.Good(program)) ->
  Ready(D.Sources.edit(Some{(path, bs)}, book, program)):
  Tuple{S.an_edit_is_good(book, g, path, bs), S.an_edit_is_good(program, h, path, bs)}

def resume_empty(n: Nat, -t: Nm.Trie<Bk.Def>, -os: List<&2, Sg.Offer>, -tried: Nm.Trie<Unit>) ->
  {Sg.Search.resume(n, Sg.Search{t, Nil{}, os, tried}) == Sg.Search{t, Nil{}, os, tried} : Sg.Search}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# Splitting a request's fuel preserves the cursor and every answer, including refusals.
def resume_add(n: Nat, +m: Nat, +s: Sg.Search) ->
  {Sg.Search.resume(Nat.add(n, m), s) == Sg.Search.resume(m, Sg.Search.resume(n, s)) : Sg.Search}:
  match n s:
    case 0n s:
      {==}
    case 1n+_ Sg.Search{t, Nil{}, os, tried}:
      Equal.sym(Sg.Search, Sg.Search.resume(m, Sg.Search{t, Nil{}, os, tried}), Sg.Search{t, Nil{}, os, tried}, resume_empty(m, t, os, tried))
    case 1n+p Sg.Search{+t, Con{Sg.Offer{+key, +k, +f, d, _}, rest}, done, +tried}:
      next = Sg.Search.try(Sg.Name.is_in(key, tried) || Sd.Name.is_eq(k, f), t, key, k, f, d, done)
      resume_add(p, m, Sg.Search{t, rest, next, Nm.Trie.set(Unit, key, Some{Unit{}}, tried)})

# Quantify over intervening reads as well as edits. In particular a
# replacement, reading a different root and restoring the text is a history.
type RequestEvent is Data:
  RequestEvent.replace{path: X.Bytes, text: X.Bytes}
  RequestEvent.read{roots: List<&2, X.Bytes>}

def History(es: List<&2, RequestEvent>, k: L.Kept) -> L.Kept:
  match es:
    case Nil{}: k
    case Con{RequestEvent.replace{path, text}, rest}:
      History(rest, L.Kept.edit(k, path, text))
    case Con{RequestEvent.read{roots}, rest}:
      History(rest, L.Asked.k(L.Front.ask(k, roots)))

def history_good(es: List<&2, RequestEvent>, +k: L.Kept, g: S.Kept.Good(k)) ->
  S.Kept.Good(History(es, k)):
  match es:
    case Nil{}:
      g
    case Con{RequestEvent.replace{+path, +text}, rest}:
      history_good(rest, L.Kept.edit(k, path, text), S.an_edit_is_good(k, g, path, text))
    case Con{RequestEvent.read{+roots}, rest}:
      +a = L.Front.ask(k, roots)
      history_good(rest, L.Asked.k(a), Pair.snd({L.Asked.r(a) == L.Fresh(L.Kept.f(k), roots) : L.Res},
        S.Kept.Good(L.Asked.k(a)), S.kept_asks_as_fresh(k, roots, g)))

def verdict_after_edits(+es: List<&2, RequestEvent>, +bundle: X.Bytes, +name: X.Bytes, -program: L.Kept) ->
  {Reply(D.Check.asked(L.Front.ask(History(es, L.Kept.first(bundle)), [name]), name, program)) ==
   D.Check.root(L.Fresh(L.Kept.f(History(es, L.Kept.first(bundle))), [name]), name) : X.Bytes}:
  check_fresh(History(es, L.Kept.first(bundle)), program, name, history_good(es, L.Kept.first(bundle), Unit{}))

# An unchanged module reply includes all failure bytes.
def module_after_edits(+es: List<&2, RequestEvent>, +bundle: X.Bytes, -book: L.Kept) ->
  {Reply(D.Compile.asked(L.Front.ask(History(es, L.Kept.first(bundle)), [X.Bytes.of("main")]), book)) ==
   G.Module.of(F.Program.write(L.Fresh(L.Kept.f(History(es, L.Kept.first(bundle))), [X.Bytes.of("main")]), True{}, True{}, False{}), True{}) : X.Bytes}:
  compile_fresh(book, History(es, L.Kept.first(bundle)), history_good(es, L.Kept.first(bundle), Unit{}))
