# The core (../impl.bend) as a session, to measure the check of each def alone. Commands:
#   B tokens   more of the book (the bytes of src/Solver/scripts/book.ts)
#   K          the book is whole: the core gets it. The reply: how many defs
#   other      a command of the core, as it is
import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Program/reader.bend as R
import ../impl.bend as C
import ../solver.bend as V

type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

type Host is Type:
  Host.read{r: R.Reader}
  Host.core{c: C.Core}

type Back is Type:
  Back{r: List<&2, Word(8n)>, h: Host}

def Host.made(ds: Maybe<List<&2, Bk.Def>>) -> Back:
  match ds:
    case Some{+ds}:
      Back{C.Bytes.four(U32.from_nat(List.length(&2, Bk.Def, ds)), Nil{}), Host.core{V.Core.book(V.Sizes.of(0n, ds), ds, C.Core.first())}}
    case None{}:
      Back{Nil{}, Host.core{C.Core.first()}}

def Host.reply(r: C.Reply) -> Back:
  match r:
    case C.Reply{bs, c}:
      Back{bs, Host.core{c}}

def Host.text(whole: Bool, r: R.Reader, bs: List<&2, Word(8n)>) -> Back:
  match whole:
    case True{}:
      Host.made(R.Reader.done(r))
    case False{}:
      Back{Nil{}, Host.read{R.Reader.take(r, bs)}}

def Host.step(h: Host, i: List<&2, Word(8n)>) -> Back:
  match h i:
    case Host.read{r} Con{b, bs}:
      Host.text(U32.is_eq(Sd.Byte.to_u32(b), 75), r, bs)
    case Host.read{r} Nil{}:
      Back{Nil{}, Host.read{r}}
    case Host.core{c} i:
      Host.reply(C.Core.run(i, c))

def Live.turn(n: Nat, b: Back) -> Live:
  match n b:
    case 0n _:
      End{}
    case 1n+p Back{r, h}:
      Do{r, i => Live.turn(p, Host.step(h, i))}

def main(i: List<&2, Word(8n)>) -> Live:
  Live.turn(U32.to_nat(4294967295), Host.step(Host.read{R.Reader.start()}, i))
