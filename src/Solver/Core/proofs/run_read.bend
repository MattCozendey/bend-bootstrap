import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../laws.bend as L
import ../run.bend as R
import ../write.bend as W
import ./write.bend as Wp
import ./run_cut.bend as Cu

# The bytes of defs, one after the other, are those of a book
# ===========================================================

# go on from a stack that is known by an equation
def go_cong(-xs: List<&2, Word(8n)>, -m: Maybe<List<&2, Bk.Item>>, -n: Maybe<List<&2, Bk.Item>>, e: {m == n : Maybe<List<&2, Bk.Item>>}) -> {Bk.Book.read.go(xs, m) == Bk.Book.read.go(xs, n) : Maybe<List<&2, Bk.Def>>}:
  Equal.cong(Maybe<List<&2, Bk.Item>>, Maybe<List<&2, Bk.Def>>, x => Bk.Book.read.go(xs, x), m, n, e)

def Goal(-s: List<&2, Word(8n)>, -m: Maybe<List<&2, Bk.Item>>, -r: List<&2, Word(8n)>, -d: Bk.Def, -X: List<&2, Bk.Def>) -> Data:
  {Bk.Book.read.go(List.append(&2, Word(8n), s, r), m) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, X}}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}

def feed_in(m: Maybe<List<&2, Bk.Item>>, +rest: List<&2, Word(8n)>, -r: List<&2, Word(8n)>, -d: Bk.Def, -X: List<&2, Bk.Def>, -mX: Maybe<List<&2, Bk.Item>>, -mN: Maybe<List<&2, Bk.Item>>,
  e: {mX == Cu.On.maybe(m, X) : Maybe<List<&2, Bk.Item>>}, f: {mN == Cu.On.maybe(m, Nil{}) : Maybe<List<&2, Bk.Item>>}, c: Cu.Tr(Cu.Clean.maybe(m)),
  h: {Bk.Book.read.go(rest, mN) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>},
  rec: @us: List<&2, Bk.Item> -> @c: Cu.Tr(Cu.Clean(us)) -> @h: {Bk.Book.read.go(rest, Some{Cu.On(us, Nil{})}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>} -> Goal(rest, Some{Cu.On(us, X)}, r, d, X)) ->
  Goal(rest, mX, r, d, X):
  match m e f c:
    case None{} e f c:
      Cu.go_none(rest, Con{d, Nil{}}, Goal(rest, mX, r, d, X), (%f : {Bk.Book.read.go(rest, _) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}; h))
    case Some{+u} e f c:
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(List.append(&2, Word(8n), rest, r), mX), Bk.Book.read.go(List.append(&2, Word(8n), rest, r), Some{Cu.On(u, X)}), Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, X}}, Nil{}}}),
        go_cong(List.append(&2, Word(8n), rest, r), mX, Some{Cu.On(u, X)}, e),
        rec(u, c, (%f : {Bk.Book.read.go(rest, _) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}; h)))

def empty_is(-A: Data, xs: List<&2, A>, h: Cu.Tr(List.is_empty(&2, A, xs))) -> {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      K.ff({Con{x, t} == Nil{} : List<&2, A>}, h)

def Head(ds: List<&2, Bk.Def>, d: Bk.Def) -> Bk.Def:
  match ds:
    case Nil{}:
      d
    case Con{x, _}:
      x

# the last token: the stack is a def on the defs X
def feed_last(-us: List<&2, Bk.Item>, z: Cu.Sole<us>, -b: Word(8n), -r: List<&2, Word(8n)>, -d: Bk.Def, -X: List<&2, Bk.Def>,
  h: {Bk.Book.read.go(Nil{}, Bk.Book.read.defs(Cu.On(us, Nil{}))) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}) -> Goal(Nil{}, Bk.Book.read.defs(Cu.On(us, X)), r, d, X):
  match z:
    case Cu.Sole{+x, +e}:
      %Equal.sym(List<&2, Bk.Item>, us, Con{Bk.Item.def{x}, Nil{}}, e) : Goal(Nil{}, Bk.Book.read.defs(Cu.On(_, X)), r, d, X)
      Equal.cong(Bk.Def, Maybe<List<&2, Bk.Def>>, y => Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{y, X}}, Nil{}}}), x, d,
        Equal.cong(List<&2, Bk.Def>, Bk.Def, ds => Head(ds, x), Con{x, Nil{}}, Con{d, Nil{}},
          Cu.same(List<&2, Bk.Def>, Con{x, Nil{}}, Con{d, Nil{}}, (%e : {Bk.Book.read.go(Nil{}, Bk.Book.read.defs(Cu.On(_, Nil{}))) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}; h))))

def last_eq(-us: List<&2, Bk.Item>, -un: List<&2, Bk.Item>, -rest: List<&2, Word(8n)>, -b: Word(8n), -n: Nat, -d: Bk.Def, eu: {un == us : List<&2, Bk.Item>}, en: {n == 12n : Nat}, +er: {rest == Nil{} : List<&2, Word(8n)>},
  h: {Bk.Book.read.go(rest, Bk.Book.read.token(n, Cu.On(us, Nil{}), b)) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}) ->
  {Bk.Book.read.go(Nil{}, Bk.Book.read.defs(Cu.On(un, Nil{}))) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}:
  %Equal.sym(List<&2, Bk.Item>, un, us, eu) : {Bk.Book.read.go(Nil{}, Bk.Book.read.defs(Cu.On(_, Nil{}))) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}
  %en : {Bk.Book.read.go(Nil{}, Bk.Book.read.token(_, Cu.On(us, Nil{}), b)) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}
  %er : {Bk.Book.read.go(_, Bk.Book.read.token(n, Cu.On(us, Nil{}), b)) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}
  h

def feed_end(-us: List<&2, Bk.Item>, +rest: List<&2, Word(8n)>, -b: Word(8n), -n: Nat, -r: List<&2, Word(8n)>, -d: Bk.Def, -X: List<&2, Bk.Def>, +un: List<&2, Bk.Item>, +eu: {un == us : List<&2, Bk.Item>},
  c: Cu.Tr(Cu.Clean(un)), +en: {n == 12n : Nat}, +er: {rest == Nil{} : List<&2, Word(8n)>},
  h: {Bk.Book.read.go(rest, Bk.Book.read.token(n, Cu.On(us, Nil{}), b)) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}) -> Goal(rest, Bk.Book.read.token(n, Cu.On(us, X), b), r, d, X):
  %Equal.sym(List<&2, Word(8n)>, rest, Nil{}, er) : Goal(_, Bk.Book.read.token(n, Cu.On(us, X), b), r, d, X)
  %Equal.sym(Nat, n, 12n, en) : Goal(Nil{}, Bk.Book.read.token(_, Cu.On(us, X), b), r, d, X)
  %eu : Goal(Nil{}, Bk.Book.read.defs(Cu.On(_, X)), r, d, X)
  +g = last_eq(us, un, rest, b, n, d, eu, en, er, h)
  feed_last(un, Cu.sole(un, Nil{}, Nil{}, Con{d, Nil{}}, Nil{}, c, g), b, r, d, X, g)

def feed_way(w: Nat, +us: List<&2, Bk.Item>, +rest: List<&2, Word(8n)>, +t: Word(8n), +b: Word(8n), -r: List<&2, Word(8n)>, -d: Bk.Def, -X: List<&2, Bk.Def>, +ew: {R.Tag.way(Word.to_nat(8n, t)) == w : Nat},
  g: Cu.Tr(Cu.Solid.if(w, List.is_empty(&2, Word(8n), rest), Cu.Solid(rest))), +c: Cu.Tr(Cu.Clean(us)),
  +h: {Bk.Book.read.go(rest, Bk.Book.read.token(Word.to_nat(8n, t), Cu.On(us, Nil{}), b)) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>},
  rec: @g: Cu.Tr(Cu.Solid(rest)) -> @us: List<&2, Bk.Item> -> @c: Cu.Tr(Cu.Clean(us)) -> @h: {Bk.Book.read.go(rest, Some{Cu.On(us, Nil{})}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>} -> Goal(rest, Some{Cu.On(us, X)}, r, d, X)) ->
  Goal(rest, Bk.Book.read.token(Word.to_nat(8n, t), Cu.On(us, X), b), r, d, X):
  match w:
    case 0n:
      +n = Word.to_nat(8n, t)
      feed_in(Bk.Book.read.token(n, us, b), rest, r, d, X, Bk.Book.read.token(n, Cu.On(us, X), b), Bk.Book.read.token(n, Cu.On(us, Nil{}), b),
        Cu.fst({Bk.Book.read.token(n, Cu.On(us, X), b) == Cu.On.maybe(Bk.Book.read.token(n, us, b), X) : Maybe<List<&2, Bk.Item>>}, {Cu.Clean.maybe(Bk.Book.read.token(n, us, b)) == True{} : Bool}, Cu.on_token(n, us, b, X, c, ew)),
        Cu.fst({Bk.Book.read.token(n, Cu.On(us, Nil{}), b) == Cu.On.maybe(Bk.Book.read.token(n, us, b), Nil{}) : Maybe<List<&2, Bk.Item>>}, {Cu.Clean.maybe(Bk.Book.read.token(n, us, b)) == True{} : Bool}, Cu.on_token(n, us, b, Nil{}, c, ew)),
        Cu.snd({Bk.Book.read.token(n, Cu.On(us, X), b) == Cu.On.maybe(Bk.Book.read.token(n, us, b), X) : Maybe<List<&2, Bk.Item>>}, {Cu.Clean.maybe(Bk.Book.read.token(n, us, b)) == True{} : Bool}, Cu.on_token(n, us, b, X, c, ew)),
        h, us2 => c2 => h2 => rec(g, us2, c2, h2))
    case 1n:
      feed_end(us, rest, b, Word.to_nat(8n, t), r, d, X, us, {==}, c, Cu.way_end(Word.to_nat(8n, t), ew), empty_is(Word(8n), rest, g), h)
    case 2n+_:
      K.ff(Goal(rest, Bk.Book.read.token(Word.to_nat(8n, t), Cu.On(us, X), b), r, d, X), g)

def feed_go(s: List<&2, Word(8n)>, +us: List<&2, Bk.Item>, -r: List<&2, Word(8n)>, -d: Bk.Def, -X: List<&2, Bk.Def>, g: Cu.Tr(Cu.Solid(s)), c: Cu.Tr(Cu.Clean(us)),
  h: {Bk.Book.read.go(s, Some{Cu.On(us, Nil{})}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}) -> Goal(s, Some{Cu.On(us, X)}, r, d, X):
  match s:
    case Nil{}:
      K.ff(Goal(Nil{}, Some{Cu.On(us, X)}, r, d, X), g)
    case Con{x, Nil{}}:
      K.ff(Goal(Con{x, Nil{}}, Some{Cu.On(us, X)}, r, d, X), g)
    case Con{+t, Con{+b, +rest}}:
      feed_way(R.Tag.way(Word.to_nat(8n, t)), us, rest, t, b, r, d, X, {==}, g, c, h, g2 => us2 => c2 => h2 => feed_go(rest, us2, r, d, X, g2, c2, h2))

# the bytes of a def put it before the defs that were read
def feed(+s: List<&2, Word(8n)>, -d: Bk.Def, -r: List<&2, Word(8n)>, -X: List<&2, Bk.Def>, +o: Cu.One(s, d)) -> Goal(s, Some{Con{Bk.Item.defs{X}, Nil{}}}, r, d, X):
  feed_go(s, Nil{}, r, d, X, Cu.snd({Bk.Book.read.go(s, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}, Cu.Tr(Cu.Solid(s)), o), {==},
    Cu.fst({Bk.Book.read.go(s, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) == Some{Con{d, Nil{}}} : Maybe<List<&2, Bk.Def>>}, Cu.Tr(Cu.Solid(s)), o))

# A book
# ------

def Text(ss: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      W.Write.token(11, Nil{})
    case Con{s, rest}:
      List.append(&2, Word(8n), Text(rest), s)

def assoc(-A: Data, xs: List<&2, A>, -ys: List<&2, A>, -zs: List<&2, A>) -> {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.append(&2, A, List.append(&2, A, t, ys), zs), List.append(&2, A, t, List.append(&2, A, ys, zs)), assoc(A, t, ys, zs))

def app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.append(&2, A, t, Nil{}), t, app_nil(A, t))

def text_go(ss: List<&2, List<&2, Word(8n)>>, ds: List<&2, Bk.Def>, -r: List<&2, Word(8n)>, e: Cu.Each(ss, ds)) ->
  {Bk.Book.read.go(List.append(&2, Word(8n), Text(ss), r), Some{Nil{}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{ds}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}:
  match ss ds e:
    case Nil{} Nil{} e:
      {==}
    case Nil{} Con{d, ds} e:
      Empty.absurd({Bk.Book.read.go(List.append(&2, Word(8n), Text(Nil{}), r), Some{Nil{}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, ds}}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}, e)
    case Con{s, ss} Nil{} e:
      Empty.absurd({Bk.Book.read.go(List.append(&2, Word(8n), Text(Con{s, ss}), r), Some{Nil{}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Nil{}}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}, e)
    case Con{+s, +ss} Con{+d, +ds} Cu.Both{o, e}:
      %Equal.sym(List<&2, Word(8n)>, List.append(&2, Word(8n), List.append(&2, Word(8n), Text(ss), s), r), List.append(&2, Word(8n), Text(ss), List.append(&2, Word(8n), s, r)), assoc(Word(8n), Text(ss), s, r)) :
        {Bk.Book.read.go(_, Some{Nil{}}) == Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, ds}}, Nil{}}}) : Maybe<List<&2, Bk.Def>>}
      Equal.trans(Maybe<List<&2, Bk.Def>>, Bk.Book.read.go(List.append(&2, Word(8n), Text(ss), List.append(&2, Word(8n), s, r)), Some{Nil{}}), Bk.Book.read.go(List.append(&2, Word(8n), s, r), Some{Con{Bk.Item.defs{ds}, Nil{}}}),
        Bk.Book.read.go(r, Some{Con{Bk.Item.defs{Con{d, ds}}, Nil{}}}), text_go(ss, ds, List.append(&2, Word(8n), s, r), e), feed(s, d, r, ds, o))

def text_read(+ss: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, e: Cu.Each(ss, ds)) -> {Bk.Book.read(Text(ss)) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  %app_nil(Word(8n), Text(ss)) : {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  text_go(ss, ds, Nil{}, e)

def commands_text(ss: List<&2, List<&2, Word(8n)>>, -cs: List<&2, List<&2, Word(8n)>>) -> {L.Commands.book(R.Book.commands(ss, cs), Nil{}) == L.Commands.book(cs, Text(ss)) : List<&2, Word(8n)>}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, rest}:
      commands_text(rest, Con{Con{Sd.Byte.from_u32(66), s}, cs})

# the commands of a run give the core the book
def commands_read(+rows: U32, +ss: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, e: Cu.Each(ss, ds)) -> {Bk.Book.read(L.Commands.book(R.Run.commands(rows, ss), Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}:
  %Equal.sym(List<&2, Word(8n)>, L.Commands.book(R.Book.commands(ss, Nil{}), Nil{}), Text(ss), commands_text(ss, Nil{})) : {Bk.Book.read(_) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  text_read(ss, ds, e)
