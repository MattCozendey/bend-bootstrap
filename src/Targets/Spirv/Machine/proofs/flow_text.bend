import Base
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./touched.bend as To
import ./control_text.bend as Ct
import ./flow_facts.bend as Fa
import ./flow.bend as Fl

# The words of control that a lane writes at the end of a dispatch
# ================================================================
#
# The solver computes the open sites of ./flow.bend from the text. At the end of a dispatch all that a lane writes in control has a known place, in the bank that nobody reads or in a word
# of its own, but for its count behind the slices, and for the first lane the parities of the lanes that are not there.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Bank(b: Bool) -> Fa.Facts():
  match b:
    case False{}:
      [Fa.Fact{G.Bank(), 0}]
    case True{}:
      [Fa.Fact{G.Bank(), 1}]

# the places of control that the sites write
def Writes(ss: To.Sites()) -> List<&2, Sh.Exp>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{To.Site{w, b, +i}, +rest}:
      Bool.pick(List<&2, Sh.Exp>, w && U32.is_eq(b, 0), Con{i, Writes(rest)}, Writes(rest))

def Open(c: Sh.Code, +b: Bool, +l: Nat, two: Nat, w: U32) -> To.Sites():
  Fl.Code.open(G.Group.slice(c), Nil{}, Bank(b), Fl.At{l, two, b, w})

# the word x of the slice, and the link c
def In(x: Sh.Exp) -> Sh.Exp:
  Ma.Add(Ma.V(G.Base()), x)

def Link(c: U32) -> Sh.Exp:
  In(Ma.Add(Ma.V(G.Rel()), Ma.K(c)))

def Count() -> Sh.Exp:
  In(Ma.Sub(Ma.Add(G.Counts(), Ma.V(G.Me())), Ma.V(G.Base())))

def end.first(b: Bool, +two: Nat, +w: U32) -> {Writes(Open(G.Group.end(), b, 0n, two, w)) == [Count(), Link(90), Link(91), Link(92), Link(93), Link(94), Link(95)] : List<&2, Sh.Exp>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def end.other(b: Bool, +p: Nat, +two: Nat, +w: U32) -> {Writes(Open(G.Group.end(), b, 1n+p, two, w)) == [Count()] : List<&2, Sh.Exp>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# In a pass, what is open is a frame (Fp), a word of the stack (U and the like), an entry (Ent, Fc), a copy (CH), and one that a word of control says
def Vars(ss: List<&2, Sh.Exp>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{+i, rest}:
      (Ct.Exp.has(i, [Ma.Fp(), Ma.U(), G.Ent(), G.T2(), G.Fc(), G.U0(), G.CH()]) || Ct.Exp.loads(i)) && Vars(rest)

def pass.first(b: Bool, +two: Nat, +w: U32) -> Yes(Vars(Writes(Open(G.Group.pass(), b, 0n, two, w)))):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def pass.other(b: Bool, +p: Nat, +two: Nat, +w: U32) -> Yes(Vars(Writes(Open(G.Group.pass(), b, 1n+p, two, w)))):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# what a lane needs that its law asks: no code of a lane sets where the slice and the links start, once they are set
def leaves() -> {(To.Code.leaves(G.Group.slice(G.Group.pass()), Fl.Ends()) && To.Code.leaves(G.Group.slice(G.Group.end()), Fl.Ends())) == True{} : Bool}:
  {==}

# THE START: also there each place is fixed, or depends on a variable
def start.first(b: Bool, +two: Nat, +w: U32) -> Yes(Vars(Writes(Open(G.Group.start(), b, 0n, two, w)))):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def start.other(b: Bool, +p: Nat, +two: Nat, +w: U32) -> Yes(Vars(Writes(Open(G.Group.start(), b, 1n+p, two, w)))):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}
