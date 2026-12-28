import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../impl.bend as C
import ../laws.bend as L
import ../solver.bend as V
import ../solver_spec.bend as Sp

# The core that stays, as Data
# ============================
#
# The core that stays is linear, so a proof may use it once. But a core that has the book is the core after its
# commands (Sp.Stay.Ok), and the commands are Data: so it is equal to a core that a proof builds again from them, as
# often as it needs.

def Cmds() -> Data:
  List<&2, List<&2, Word(8n)>>

# the core after the commands m, with the index of each def of ds; none: no core
def Stay.from(m: Maybe<&2, Cmds()>, +ds: List<&2, Bk.Def>) -> V.Stay:
  match m:
    case None{}:
      V.Stay.none{}
    case Some{cs}:
      V.Stay.kept{L.Core.after(cs, C.Core.first()), V.At.of(ds, 0)}

# the commands give the book ds
def Reads(m: Maybe<&2, Cmds()>, ds: List<&2, Bk.Def>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{cs}:
      {Bk.Book.read(L.Commands.book(cs, Nil{})) == Some{ds} : Maybe<List<&2, Bk.Def>>}

# st is the core after the commands m
type Copy<-st: V.Stay, -ds: List<&2, Bk.Def>> is Data:
  Copy{m: Maybe<&2, Cmds()>, e: {st == Stay.from(m, ds) : V.Stay}, read: Reads(m, ds)}

def copy(st: V.Stay, -ds: List<&2, Bk.Def>, h: Sp.Stay.Ok(st, ds)) -> Copy<st, ds>:
  match st h:
    case V.Stay.none{} _:
      Copy{None{}, {==}, Unit{}}
    case V.Stay.kept{c, at} Tuple{+cs, Tuple{+read, Tuple{+ec, +ea}}}:
      %Equal.sym(C.Core, c, L.Core.after(cs, C.Core.first()), ec) : Copy<V.Stay.kept{_, at}, ds>
      %Equal.sym(Nm.Trie<U32>, at, V.At.of(ds, 0), ea) : Copy<V.Stay.kept{L.Core.after(cs, C.Core.first()), _}, ds>
      Copy{Some{cs}, {==}, read}

# the core built again has the book
def from_ok(m: Maybe<&2, Cmds()>, +ds: List<&2, Bk.Def>, read: Reads(m, ds)) -> Sp.Stay.Ok(Stay.from(m, ds), ds):
  match m:
    case None{}:
      Unit{}
    case Some{+cs}:
      Tuple{cs, Tuple{read, Tuple{{==}, {==}}}}

