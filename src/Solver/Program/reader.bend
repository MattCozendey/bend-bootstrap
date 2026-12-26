import Base
import ../../Book/impl.bend as Bk

# The book, read as its pieces come
# =================================
#
# The simple reader: it steps byte by byte with the steps of Bk.Book.read. proofs/reader.bend proves Law.Reader of it.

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
