# supersolver: the program that keeps a book and answers questions on it
# ======================================================================
#
# main is a session (README 1.3): the input and the responses of the host are the commands,
# and each request that it makes of the host is the reply to one. A command is one letter and
# its bytes:
#
#   B book   keep the book: operation 1 of the Solver Contract. The reply is O, or ? when the
#            bytes are no book
#   C        ask of each def that it is proven: operations 2, 3 and 4. The reply has a byte for
#            each def: 1 for found, 0 for none, ? for unknown
#   E book   put the first def of the book in the place of the def of its name, or as a new
#            last def, and ask that it is proven, and so of each def whose last check read
#            what the edit changed. The reply has a byte for each of them, as for C, the
#            edited def first
#
# No proof of the supersolver is written yet, so no reply is certain.

import Base
import ./Shared/shared.bend as Sd
import ./Book/impl.bend as Bk
import ./solver_contract/spec.bend as Contract
import ./Solver/impl.bend as S

# A session asks its host with a constructor whose name is Do (Session/impl.bend). In the book of
# this program only the names of this file have no path before them. So its type is here
type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

# a reply, and the compiled instance after it
type Step is Data:
  Step{reply: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>}

def Step.reply(s: Step) -> List<&2, Word(8n)>:
  match s:
    case Step{reply, _}:
      reply

def Step.state(s: Step) -> Maybe<&2, S.Compiled>:
  match s:
    case Step{_, state}:
      state

def Verdict.byte(v: Contract.Verdict) -> Word(8n):
  match v:
    case Contract.Verdict.Found{}:
      Sd.Byte.from_u32(49)
    case Contract.Verdict.None{}:
      Sd.Byte.from_u32(48)
    case Contract.Verdict.Unknown{}:
      Sd.Byte.from_u32(63)

def Rows.bytes(rows: List<&2, S.Row>) -> List<&2, Word(8n)>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{S.Row{_, verdict, _, _}, rest}:
      Con{Verdict.byte(verdict), Rows.bytes(rest)}

# of each def, that it is proven
def Batch.proven(ds: List<&2, Bk.Def>) -> List<&2, S.Question>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, _, _, _}, rest}:
      Con{
        S.Question{Con{S.Asked{S.Position{k, S.Claim.Proven{}}, Contract.Obey{}}, Nil{}}, Contract.Ignore{}},
        Batch.proven(rest)
      }

def Limits.most() -> Contract.Limits:
  Contract.Limits{4294967295, 0, 0, 0}

def Step.back(reply: List<&2, Word(8n)>, back: S.Compiled & List<&2, S.Question>) -> Step:
  match back:
    case (compiled, _):
      Step{reply, Some{compiled}}

# the reply of one page of a session, and the compiled instance that the session gives back
def Step.of(solved: Contract.Solved<S.Page, S.Session>) -> Step:
  match solved:
    case Contract.Solved{S.Page{rows}, session, _, _}:
      Step.back(Rows.bytes(rows), S.Solver.end(session))

def Ask.all(c: S.Compiled) -> Step:
  match c:
    case S.Compiled{S.Instance{+ds, open}, count, names, keys, tt, tb, all, users}:
      Step.of(
        S.Solver.page(
          S.Solver.start(
            S.Compiled{S.Instance{ds, open}, count, names, keys, tt, tb, all, users},
            Batch.proven(ds),
            Contract.ImpliedVerdict.Nothing{}
          ),
          4294967295,
          Limits.most()
        )
      )

# after an edit: of the def, and of each def whose last check read what changed, that it is
# proven
def Ask.again(e: S.Edited) -> Step:
  match e:
    case S.Edited{S.Compiled{instance, count, names, +keys, tt, tb, all, users}, again}:
      Step.of(
        S.Solver.page(
          S.Solver.start(
            S.Compiled{instance, count, names, keys, tt, tb, all, users},
            S.Batch.again(again, keys),
            Contract.ImpliedVerdict.Nothing{}
          ),
          4294967295,
          Limits.most()
        )
      )

def Step.unknown(state: Maybe<&2, S.Compiled>) -> Step:
  Step{Con{Sd.Byte.from_u32(63), Nil{}}, state}

def Keep.of(book: Maybe<List<&2, Bk.Def>>, state: Maybe<&2, S.Compiled>) -> Step:
  match book:
    case Some{ds}:
      Step{Con{Sd.Byte.from_u32(79), Nil{}}, Some{S.Compiled.of(S.Instance{ds, Nil{}})}}
    case None{}:
      Step.unknown(state)

def Edit.of(book: Maybe<List<&2, Bk.Def>>, state: Maybe<&2, S.Compiled>) -> Step:
  match book state:
    case Some{Con{Bk.Def{k, A, v, o}, _}} Some{c}:
      Ask.again(S.Solver.edit(c, Bk.Def{k, A, v, o}))
    case _ s:
      Step.unknown(s)

def All.of(state: Maybe<&2, S.Compiled>) -> Step:
  match state:
    case Some{c}:
      Ask.all(c)
    case None{}:
      Step.unknown(None{})

def Step.cmd(is_b: Bool, is_c: Bool, is_e: Bool, rest: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match is_b is_c is_e:
    case True{} _ _:
      Keep.of(Bk.Book.read(rest), state)
    case False{} True{} _:
      All.of(state)
    case False{} False{} True{}:
      Edit.of(Bk.Book.read(rest), state)
    case False{} False{} False{}:
      Step.unknown(state)

# the reply to a command, and the compiled instance after it
def Step.on(i: List<&2, Word(8n)>, state: Maybe<&2, S.Compiled>) -> Step:
  match i:
    case Nil{}:
      Step.unknown(state)
    case Con{+b, rest}:
      Step.cmd(
        U32.is_eq(Sd.Byte.to_u32(b), 66),
        U32.is_eq(Sd.Byte.to_u32(b), 67),
        U32.is_eq(Sd.Byte.to_u32(b), 69),
        rest,
        state
      )

# the session: at most n commands
def serve(n: Nat, state: Maybe<&2, S.Compiled>, i: List<&2, Word(8n)>) -> Live:
  match n:
    case 0n:
      End{}
    case 1n+p:
      +s = Step.on(i, state)
      Do{Step.reply(s), r => serve(p, Step.state(s), r)}

def main(i: List<&2, Word(8n)>) -> Live:
  serve(U32.to_nat(4294967295), None{}, i)
