import Base
import ../../../Book/impl.bend as Bk
import ../protocol.bend as P
import ./turns.bend as L

# A reader byte by byte
# =====================
#
# It steps with the steps of Bk.Book.read, so its law is short. The proof of ../reader.bend (./reader.bend) goes by way of it.

# st: the stack after all whole tokens. tag: the first byte of a token whose second byte did not come yet
type Reader is Type:
  Reader{st: Maybe<List<&2, Bk.Item>>, tag: Maybe<&2, Word(8n)>}

def Reader.start() -> Reader:
  Reader{Some{Nil{}}, None{}}

def Reader.go(bs: List<&2, Word(8n)>, st: Maybe<List<&2, Bk.Item>>) -> Reader:
  match bs:
    case Nil{}:
      Reader{st, None{}}
    case Con{tag, Nil{}}:
      Reader{st, Some{tag}}
    case Con{tag, Con{b, rest}}:
      Reader.go(rest, Bk.Book.read.step(st, tag, b))

# one more piece, which can begin and end in the middle of a token
def Reader.take(r: Reader, bs: List<&2, Word(8n)>) -> Reader:
  match r:
    case Reader{st, None{}}:
      Reader.go(bs, st)
    case Reader{st, Some{tag}}:
      Reader.go(Con{tag, bs}, st)

def Reader.done(r: Reader) -> Maybe<List<&2, Bk.Def>>:
  match r:
    case Reader{st, None{}}:
      Bk.Book.read.done(st)
    case Reader{_, Some{_}}:
      None{}

# Its law
# -------

# to feed a piece is to have read all bytes at once
def go_app(xs: P.Bytes(), +ys: P.Bytes(), -st: Maybe<List<&2, Bk.Item>>) -> {Reader.go(List.append(&2, Word(8n), xs, ys), st) == Reader.take(Reader.go(xs, st), ys) : Reader}:
  match xs:
    case Nil{}:
      {==}
    case Con{t, Nil{}}:
      {==}
    case Con{t, Con{b, rest}}:
      go_app(rest, ys, Bk.Book.read.step(st, t, b))

def go_done(xs: P.Bytes(), -st: Maybe<List<&2, Bk.Item>>) -> {Reader.done(Reader.go(xs, st)) == Bk.Book.read.go(xs, st) : Maybe<List<&2, Bk.Def>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{t, Nil{}}:
      {==}
    case Con{t, Con{b, rest}}:
      go_done(rest, Bk.Book.read.step(st, t, b))

def fed(ps: List<&2, P.Bytes()>) -> {L.Fed(~Reader, ~Reader.start(), ~Reader.take, ps) == Reader.go(L.Joined(ps), Some{Nil{}}) : Reader}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +before}:
      Equal.trans(Reader, Reader.take(L.Fed(~Reader, ~Reader.start(), ~Reader.take, before), p), Reader.take(Reader.go(L.Joined(before), Some{Nil{}}), p), Reader.go(List.append(&2, Word(8n), L.Joined(before), p), Some{Nil{}}),
        Equal.cong(Reader, Reader, r => Reader.take(r, p), L.Fed(~Reader, ~Reader.start(), ~Reader.take, before), Reader.go(L.Joined(before), Some{Nil{}}), fed(before)),
        Equal.sym(Reader, Reader.go(List.append(&2, Word(8n), L.Joined(before), p), Some{Nil{}}), Reader.take(Reader.go(L.Joined(before), Some{Nil{}}), p), go_app(L.Joined(before), p, Some{Nil{}})))

def law_reader() -> L.Law.Reader(~Reader, ~Reader.start(), ~Reader.take, ~Reader.done):
  +ps => Equal.trans(Maybe<List<&2, Bk.Def>>, Reader.done(L.Fed(~Reader, ~Reader.start(), ~Reader.take, ps)), Reader.done(Reader.go(L.Joined(ps), Some{Nil{}})), Bk.Book.read(L.Joined(ps)),
    Equal.cong(Reader, Maybe<List<&2, Bk.Def>>, r => Reader.done(r), L.Fed(~Reader, ~Reader.start(), ~Reader.take, ps), Reader.go(L.Joined(ps), Some{Nil{}}), fed(ps)), go_done(L.Joined(ps), Some{Nil{}}))
