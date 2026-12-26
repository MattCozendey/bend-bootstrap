import Base
import ../../../Book/impl.bend as Bk
import ../protocol.bend as P
import ./turns.bend as L
import ../reader.bend as R

# The simple reader has the book of all pieces
# ============================================

# to feed a piece is to have read all bytes at once
def go_app(xs: P.Bytes(), +ys: P.Bytes(), -st: Maybe<List<&2, Bk.Item>>) -> {R.Reader.go(List.append(&2, Word(8n), xs, ys), st) == R.Reader.take(R.Reader.go(xs, st), ys) : R.Reader}:
  match xs:
    case Nil{}:
      {==}
    case Con{t, Nil{}}:
      {==}
    case Con{t, Con{b, rest}}:
      go_app(rest, ys, Bk.Book.read.step(st, t, b))

def go_done(xs: P.Bytes(), -st: Maybe<List<&2, Bk.Item>>) -> {R.Reader.done(R.Reader.go(xs, st)) == Bk.Book.read.go(xs, st) : Maybe<List<&2, Bk.Def>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{t, Nil{}}:
      {==}
    case Con{t, Con{b, rest}}:
      go_done(rest, Bk.Book.read.step(st, t, b))

def fed(ps: List<&2, P.Bytes()>) -> {L.Fed(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ps) == R.Reader.go(L.Joined(ps), Some{Nil{}}) : R.Reader}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +before}:
      Equal.trans(R.Reader, R.Reader.take(L.Fed(~R.Reader, ~R.Reader.start(), ~R.Reader.take, before), p), R.Reader.take(R.Reader.go(L.Joined(before), Some{Nil{}}), p), R.Reader.go(List.append(&2, Word(8n), L.Joined(before), p), Some{Nil{}}),
        Equal.cong(R.Reader, R.Reader, r => R.Reader.take(r, p), L.Fed(~R.Reader, ~R.Reader.start(), ~R.Reader.take, before), R.Reader.go(L.Joined(before), Some{Nil{}}), fed(before)),
        Equal.sym(R.Reader, R.Reader.go(List.append(&2, Word(8n), L.Joined(before), p), Some{Nil{}}), R.Reader.take(R.Reader.go(L.Joined(before), Some{Nil{}}), p), go_app(L.Joined(before), p, Some{Nil{}})))

def law_reader() -> L.Law.Reader(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ~R.Reader.done):
  +ps => Equal.trans(Maybe<List<&2, Bk.Def>>, R.Reader.done(L.Fed(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ps)), R.Reader.done(R.Reader.go(L.Joined(ps), Some{Nil{}})), Bk.Book.read(L.Joined(ps)),
    Equal.cong(R.Reader, Maybe<List<&2, Bk.Def>>, r => R.Reader.done(r), L.Fed(~R.Reader, ~R.Reader.start(), ~R.Reader.take, ps), R.Reader.go(L.Joined(ps), Some{Nil{}}), fed(ps)), go_done(L.Joined(ps), Some{Nil{}}))
