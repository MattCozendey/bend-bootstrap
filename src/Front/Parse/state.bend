import Base
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../../Shared/tree.bend as Tr

# The state of the parser
# =======================

# What the parser knows of the program: the names, the declarations so far, and the file: its namespace,
# and the namespaces that its aliases stand for. over: this is a host file (../Host/impl.bend) or an import of one,
# where Host.k is Base's k, and a declaration can take the place of another one
type Alias is Data:
  Alias{k: X.Bytes, ns: X.Bytes}

type World is Data:
  World{ns: X.Names, bk: T.Book, own: X.Bytes, al: List<&2, Alias>, over: Bool, qm: Tr.Tree<Maybe<&2, Maybe<&2, U32>>>}

# c: the place; sc: the binder that each name in scope stands for; fr: the number of the next binder; an: the
# places where a ":" ends a statement, found by a try that failed
type State is Data:
  State{c: X.Cur, sc: Tr.Tree<Maybe<&2, U32>>, fr: U32, an: Tr.Tree<Maybe<&2, Bool>>, w: World}

type Out<-A: Data> is Data:
  Got{s: State, a: A}
  # at: a byte of the file
  Bad{at: U32, why: String}

def P(A: Data) -> Type:
  State -> Out<A>

def P.pure(-A: Data, x: A) -> P(A):
  s => Got{s, x}

def P.bind.go(-A: Data, -B: Data, r: Out<A>, f: A -> P(B)) -> Out<B>:
  match r:
    case Got{s, a}:
      f(a)(s)
    case Bad{at, why}:
      Bad{at, why}

def P.bind(-A: Data, -B: Data, m: P(A), f: A -> P(B)) -> P(B):
  s => P.bind.go(A, B, m(s), f)

def P.if(-A: Data, c: Bool, yes: Unit -> P(A), no: Unit -> P(A)) -> P(A):
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

# The parts of the state
# ----------------------

def State.cur(s: State) -> X.Cur:
  match s:
    case State{c, _, _, _, _}:
      c

def State.world(s: State) -> World:
  match s:
    case State{_, _, _, _, w}:
      w

def State.move(s: State, c: X.Cur) -> State:
  match s:
    case State{_, sc, fr, an, w}:
      State{c, sc, fr, an, w}

def P.cur() -> P(X.Cur):
  +s => Got{s, State.cur(s)}

def P.move(c: X.Cur) -> P(Unit):
  s => Got{State.move(s, c), Unit{}}

def P.at() -> P(U32):
  +s => Got{s, X.Cur.at(State.cur(s))}

def P.col() -> P(U32):
  +s => Got{s, X.Cur.col(State.cur(s))}

def P.peek() -> P(U32):
  +s => Got{s, X.Cur.peek(State.cur(s))}

# s itself when it is at a character past each space and #, the last of them
def P.skip.if(stop: Bool, +s: State) -> Out<Unit>:
  match stop:
    case True{}:
      Got{s, Unit{}}
    case False{}:
      Got{State.move(s, X.Cur.skip(State.cur(s))), Unit{}}

def P.skip() -> P(Unit):
  +s => P.skip.if(U32.is_gt(X.Cur.peek(State.cur(s)), 35), s)

def P.step(n: Nat) -> P(Unit):
  +s => Got{State.move(s, X.Cur.move(n, State.cur(s))), Unit{}}

def P.fail(-A: Data, why: String) -> P(A):
  s => Bad{X.Cur.at(State.cur(s)), why}

def P.need(c: Bool, why: String) -> P(Unit):
  match c:
    case True{}:
      P.pure(Unit, Unit{})
    case False{}:
      P.fail(Unit, why)

def State.scope(s: State) -> Tr.Tree<Maybe<&2, U32>>:
  match s:
    case State{_, sc, _, _, _}:
      sc

def State.rescope(s: State, sc: Tr.Tree<Maybe<&2, U32>>) -> State:
  match s:
    case State{c, _, fr, an, w}:
      State{c, sc, fr, an, w}

# the names in scope; and back to those of before
def P.scope() -> P(Tr.Tree<Maybe<&2, U32>>):
  +s => Got{s, State.scope(s)}

def P.rescope(sc: Tr.Tree<Maybe<&2, U32>>) -> P(Unit):
  s => Got{State.rescope(s, sc), Unit{}}

def State.fresh(s: State) -> Out<U32>:
  match s:
    case State{c, sc, +fr, an, w}:
      Got{State{c, sc, U32.add(fr, 1), an, w}, fr}

def P.fresh() -> P(U32):
  s => State.fresh(s)

def P.push(k: U32, i: U32) -> P(Unit):
  +s => Got{State.rescope(s, Tr.Tree.add(~U32, State.scope(s), k, i)), Unit{}}

# a new binder of the name k
def P.open(+k: U32) -> P(U32):
  do P<U32>:
    +i : U32 <- P.fresh
    P.if(Unit, U32.is_eq(k, X.K.any), u => P.pure(Unit, Unit{}), u => P.push(k, i))
    return i

def State.marked(s: State, at: U32) -> Bool:
  match s:
    case State{_, _, _, an, _}:
      Maybe.is_some(&2, Bool, Tr.Tree.get(~Bool, an, at))

def P.marked(at: U32) -> P(Bool):
  +s => Got{s, State.marked(s, at)}

# back to the place c, where the ":" ends a statement
def State.back(s: State, +c: X.Cur) -> State:
  match s:
    case State{_, sc, fr, an, w}:
      State{c, sc, fr, Tr.Tree.add(~Bool, an, X.Cur.at(c), True{}), w}

def P.back(c: X.Cur) -> P(Unit):
  s => Got{State.back(s, c), Unit{}}

# Tokens
# ------

def P.take.if(hit: Bool, t: String, s: State) -> Out<Bool>:
  match hit:
    case True{}:
      P.bind(Unit, Bool, P.step(X.Text.len(t)), u => P.pure(Bool, True{}))(s)
    case False{}:
      Got{s, False{}}

# past t, when it is here
def P.take(+t: String) -> P(Bool):
  +s => P.take.if(X.Cur.has(State.cur(s), t), t, s)

def P.has(t: String) -> P(Bool):
  +s => Got{s, X.Cur.has(State.cur(s), t)}

def P.eat(+t: String) -> P(Unit):
  do P<Unit>:
    P.skip
    hit : Bool <- P.take(t)
    P.need(hit, t)

# past the word t, when it is here
def P.word(+t: String) -> P(Bool):
  do P<Bool>:
    P.skip
    +c : X.Cur <- P.cur
    P.if(Bool, X.Cur.has_word(c, t), u => P.take(t), u => P.pure(Bool, False{}))

def P.has_word(+t: String) -> P(Bool):
  do P<Bool>:
    P.skip
    +c : X.Cur <- P.cur
    return X.Cur.has_word(c, t)

# Names
# -----

def World.names(w: World) -> X.Names:
  match w:
    case World{ns, _, _, _, _, _}:
      ns

def World.book(w: World) -> T.Book:
  match w:
    case World{_, bk, _, _, _, _}:
      bk

def World.rename(w: World, ns: X.Names) -> World:
  match w:
    case World{_, bk, own, al, over, qm}:
      World{ns, bk, own, al, over, qm}

def World.rebook(w: World, bk: T.Book) -> World:
  match w:
    case World{ns, _, own, al, over, qm}:
      World{ns, bk, own, al, over, qm}

def State.reworld(s: State, w: World) -> State:
  match s:
    case State{c, sc, fr, an, _}:
      State{c, sc, fr, an, w}

def P.world() -> P(World):
  +s => Got{s, State.world(s)}

def P.book() -> P(T.Book):
  +s => Got{s, World.book(State.world(s))}

def P.rebook(b: T.Book) -> P(Unit):
  +s => Got{State.reworld(s, World.rebook(State.world(s), b)), Unit{}}

def State.named(r: X.Names & U32, +s: State) -> Out<U32>:
  (ns, k) = r
  Got{State.reworld(s, World.rename(State.world(s), ns)), k}

def World.over(w: World) -> Bool:
  match w:
    case World{_, _, _, _, over, _}:
      over

def Text.host() -> String:
  "Host."

def World.bare.if(c: Bool, +k: X.Bytes) -> X.Bytes:
  match c:
    case True{}:
      Bool.pick(X.Bytes, X.Bytes.starts(Text.host, k), List.drop(&2, Word(8n), k, X.Text.len(Text.host)), k)
    case False{}:
      k

# the name that k stands for
def World.bare(w: World, +k: X.Bytes) -> X.Bytes:
  World.bare.if(World.over(w), k)

# the number of the name k
def P.name_id(k: X.Bytes) -> P(U32):
  +s => State.named(X.Names.add(World.names(State.world(s)), World.bare(State.world(s), k)), s)

def P.name_id.if(over: Bool, +k: X.Bytes, +h: U32, +s: State) -> Out<U32>:
  match over:
    case True{}:
      P.name_id(k)(s)
    case False{}:
      State.named(X.Names.add.hashed(World.names(State.world(s)), k, h), s)

# the same, where h is Nm.Name.hash(k): a host file goes by the bare names
def P.name_id.hashed(+k: X.Bytes, +h: U32) -> P(U32):
  +s => P.name_id.if(World.over(State.world(s)), k, h, s)

def P.text(k: U32) -> P(X.Bytes):
  +s => Got{s, X.Names.text(World.names(State.world(s)), k)}

# whether the book has a declaration k, or, if ctr, a constructor k
def Book.has(ctr: Bool, b: T.Book, k: Maybe<&2, U32>) -> Bool:
  match ctr k:
    case _ None{}:
      False{}
    case True{} Some{k}:
      Maybe.is_some(&2, T.Own, T.Book.own(b, k))
    case False{} Some{k}:
      Maybe.is_some(&2, T.Tld, T.Book.tld(b, k))

def World.has(w: World, ctr: Bool, k: X.Bytes) -> Bool:
  match w:
    case World{ns, bk, _, _, _, _}:
      Book.has(ctr, bk, X.Names.find(ns, k))

def World.qual.if(own: X.Bytes, k: X.Bytes) -> X.Bytes:
  match own:
    case Nil{}:
      k
    case Con{c, r}:
      X.Bytes.cat(Con{c, r}, Con{Sd.Byte.from_u32(58), k})

# k in the namespace of the file
def World.qual(w: World, k: X.Bytes) -> X.Bytes:
  match w:
    case World{_, _, own, _, _, _}:
      World.qual.if(own, k)

# The names of the file
# ----------------------
#
# qm has, for the number of a name k of the source, the number of k in the namespace of the file, or that it has none yet.
# The front end names k so only where it declares it and where it picks it (P.new, P.own.got), so qm stays right for the file

def World.qm(w: World) -> Tr.Tree<Maybe<&2, Maybe<&2, U32>>>:
  match w:
    case World{_, _, _, _, _, qm}:
      qm

def World.qm.put(w: World, +k: U32, m: Maybe<&2, U32>) -> World:
  match w:
    case World{ns, bk, own, al, over, qm}:
      World{ns, bk, own, al, over, Tr.Tree.add(~Maybe<&2, U32>, qm, k, m)}

def P.qual.at(got: Maybe<&2, Maybe<&2, U32>>, +k: U32, +t: X.Bytes, +s: State) -> Out<Maybe<&2, U32>>:
  match got:
    case Some{m}:
      Got{s, m}
    case None{}:
      +w = State.world(s)
      +m = X.Names.find(World.names(w), World.qual(w, t))
      Got{State.reworld(s, World.qm.put(w, k, m)), m}

# the number of the name t, whose number is k, in the namespace of the file
def P.qual(+k: U32, +t: X.Bytes) -> P(Maybe<&2, U32>):
  +s => P.qual.at(Tr.Tree.get(~Maybe<&2, U32>, World.qm(State.world(s)), k), k, t, s)

# k, in the namespace of the file, has the number i
def P.qual.set(+k: U32, +i: U32) -> P(U32):
  +s => Got{State.reworld(s, World.qm.put(State.world(s), k, Some{i})), i}

def Alias.find.if(hit: Bool, ns: X.Bytes, rest: Unit -> Maybe<&2, X.Bytes>) -> Maybe<&2, X.Bytes>:
  match hit:
    case True{}:
      Some{ns}
    case False{}:
      rest(Unit{})

def Alias.find(al: List<&2, Alias>, +k: X.Bytes) -> Maybe<&2, X.Bytes>:
  match al:
    case Nil{}:
      None{}
    case Con{Alias{j, ns}, r}:
      Alias.find.if(Nm.Name.same(j, k), ns, u => Alias.find(r, k))

def World.alias(w: World, k: X.Bytes) -> Maybe<&2, X.Bytes>:
  match w:
    case World{_, _, _, al, _, _}:
      Alias.find(al, k)

# the namespace of the alias that heads a name, and the rest of the name
def World.aliased.at(m: Maybe<&2, X.Bytes>, rest: X.Bytes) -> Maybe<&2, X.Bytes>:
  match m:
    case None{}:
      None{}
    case Some{ns}:
      Some{World.qual.if(ns, rest)}

def World.aliased.of(w: World, r: Maybe<&2, Sigma<&2, &2, X.Bytes, _ => X.Bytes>>) -> Maybe<&2, X.Bytes>:
  match r:
    case None{}:
      None{}
    case Some{(a, rest)}:
      World.aliased.at(World.alias(w, a), rest)

def World.aliased(w: World, k: X.Bytes) -> Maybe<&2, X.Bytes>:
  World.aliased.of(w, X.Bytes.split(k, 46))

# the number of the name t, which m is when the names have t. A host file goes by its bare names
def P.pick.id(m: Maybe<&2, U32>, +t: X.Bytes, over: Bool) -> P(U32):
  match m over:
    case Some{i} False{}:
      P.pure(U32, i)
    case _ _:
      P.name_id(t)

# the same, when q, whose number is mq, is not declared: k, when it is, and else q
def P.pick.k(+q: X.Bytes, +mq: Maybe<&2, U32>, +k: X.Bytes, +ctr: Bool, +w: World) -> P(U32):
  +mk = X.Names.find(World.names(w), k)
  P.if(U32, Book.has(ctr, World.book(w), mk), u => P.pick.id(mk, k, World.over(w)), u => P.pick.id(mq, q, World.over(w)))

# the number of q, when it is declared or k is not, and else that of k
def P.pick.at(+q: X.Bytes, +k: X.Bytes, +ctr: Bool, +w: World) -> P(U32):
  +mq = X.Names.find(World.names(w), q)
  P.if(U32, Book.has(ctr, World.book(w), mq), u => P.pick.id(mq, q, World.over(w)), u => P.pick.k(q, mq, k, ctr, w))

# a name of the file, or else of Base
def P.own.text(+k: X.Bytes, +ctr: Bool) -> P(U32):
  +s => P.pick.at(World.qual(State.world(s), k), k, ctr, State.world(s))(s)

# the name t of the file, whose number there is mq: when it has none, it gets one, and qm has it
def P.own.got(mq: Maybe<&2, U32>, +k: U32, +t: X.Bytes, +w: World) -> P(U32):
  match mq:
    case Some{i}:
      P.pure(U32, i)
    case None{}:
      P.bind(U32, U32, P.name_id(World.qual(w, t)), +i => P.qual.set(k, i))

# P.own.text for the name t whose number is k, by qm. The names give t the number k
def P.own.at(+mq: Maybe<&2, U32>, +k: U32, +t: X.Bytes, +ctr: Bool, +w: World) -> P(U32):
  P.if(U32, Book.has(ctr, World.book(w), mq), u => P.own.got(mq, k, t, w),
    u => P.if(U32, Book.has(ctr, World.book(w), Some{k}), u => P.pure(U32, k), u => P.own.got(mq, k, t, w)))

def P.own.id(+k: U32, +t: X.Bytes, +ctr: Bool) -> P(U32):
  do P<U32>:
    +w : World <- P.world
    P.if(U32, World.over(w), u => P.own.text(t, ctr), u => P.bind(Maybe<&2, U32>, U32, P.qual(k, t), +mq => P.own.at(mq, k, t, ctr, w)))

# the name k that an alias can head, of the file when it is plain: own gives that
def P.reso.if(q: Maybe<&2, X.Bytes>, own: P(U32), +k: X.Bytes, +ctr: Bool, +w: World) -> P(U32):
  match q:
    case None{}:
      own
    case Some{+q}:
      +mq = X.Names.find(World.names(w), q)
      +mk = X.Names.find(World.names(w), k)
      +hq = Book.has(ctr, World.book(w), mq)
      +hk = Book.has(ctr, World.book(w), mk)
      P.if(U32, Bool.and(hq, hk),
        u => P.fail(U32, "an unambiguous name (an alias shadows it)"),
        u => P.if(U32, Bool.or(hq, Bool.not(hk)), u => P.pick.id(mq, q, World.over(w)), u => P.pick.id(mk, k, World.over(w))))

# the same for a name that an alias can head
def P.reso.text(+k: X.Bytes, +ctr: Bool) -> P(U32):
  +s => P.reso.if(World.aliased(State.world(s), k), P.own.text(k, ctr), k, ctr, State.world(s))(s)

# the same, for the name k whose number is j
def P.reso.id(+j: U32, +k: X.Bytes, +ctr: Bool) -> P(U32):
  +s => P.reso.if(World.aliased(State.world(s), k), P.own.id(j, k, ctr), k, ctr, State.world(s))(s)

def P.own(+k: U32, +ctr: Bool) -> P(U32):
  do P<U32>:
    t : X.Bytes <- P.text(k)
    P.own.id(k, t, ctr)

def P.reso(+k: U32, +ctr: Bool) -> P(U32):
  do P<U32>:
    t : X.Bytes <- P.text(k)
    P.reso.id(k, t, ctr)

def World.is_fresh(+w: World, +ctr: Bool, +k: X.Bytes) -> Bool:
  Bool.not(Bool.or(World.has(w, ctr, World.qual(w, k)), Bool.or(World.has(w, ctr, k),
    Maybe.is_some(&2, X.Bytes, World.aliased(w, k)))))

# the name of a new declaration k
def P.new(+k: U32, +ctr: Bool) -> P(U32):
  do P<U32>:
    +t : X.Bytes <- P.text(k)
    +w : World <- P.world
    P.need(Bool.or(World.over(w), World.is_fresh(w, ctr, t)), "a fresh name (a declaration or an alias has it)")
    +i : U32 <- P.name_id(World.qual(w, t))
    P.if(U32, World.over(w), u => P.pure(U32, i), u => P.qual.set(k, i))

# past the name x, from the place c
def P.past(+c: X.Cur, +x: X.Lex) -> P(Unit):
  +s => Got{State.move(s, X.Cur.past(c, X.Lex.size(x), X.Lex.rest(x))), Unit{}}

def P.lexeme.at(+c: X.Cur, +x: X.Lex) -> P(U32):
  do P<U32>:
    P.need(X.Lex.ok(x), "a name (words joined by dots)")
    P.past(c, x)
    P.name_id.hashed(X.Lex.bytes(x), Nm.Hash.end(X.Lex.hash(x)))

# a name or a keyword
def P.lexeme() -> P(U32):
  do P<U32>:
    P.skip
    +c : X.Cur <- P.cur
    P.need(X.Code.is_head(X.Cur.peek(c)), "a name")
    P.lexeme.at(c, X.Lex.read(X.Cur.bs(c), 2166136261))

def P.name() -> P(U32):
  do P<U32>:
    +k : U32 <- P.lexeme
    P.if(U32, X.K.is_word(k), u => P.fail(U32, "a name (got a keyword)"), u => P.pure(U32, k))

# a new declaration: no name is in scope
def State.reset(s: State) -> State:
  match s:
    case State{c, _, _, _, w}:
      State{c, Tr.Tree.none{}, 0, Tr.Tree.none{}, w}

def P.reset() -> P(Unit):
  s => Got{State.reset(s), Unit{}}
