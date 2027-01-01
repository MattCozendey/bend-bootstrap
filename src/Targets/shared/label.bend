import Base
import ../../Compiler/Names/impl.bend as Nm
import ../../Shared/shared.bend as Sd
import ../../Shared/order.bend as Ord

# Labels
# ======
#
# The numbers of the labels of a program, which do not depend on the order in which the labels come. A label gets its
# number from the lowest 22 bits of its hash. Of the labels that have these bits in common, only the least one does: the
# others get numbers of their own, in the order of their names. There is seldom one. All numbers are from 2^22 to 2^24.

def Name.cmp(j: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> Cmp:
  match j k:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{a, r} Con{b, s}:
      Ord.Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Name.cmp(r, s))

# Sorted lists
# ------------
#
# Lists in the order of cmp, which have no two things that are equal in it.

def Sorted.set.if(-A: Data, c: Cmp, x: A, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match c:
    case LT{}:
      Con{x, Con{y, rest}}
    case EQ{}:
      Con{x, rest}
    case GT{}:
      Con{y, more(Unit{})}

# xs with x, in place of the one that is equal to it
def Sorted.set(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +rest}:
      Sorted.set.if(A, cmp(x, y), x, y, rest, u => Sorted.set(~A, ~cmp, rest, x))

def Sorted.cut.if(-A: Data, c: Cmp, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match c:
    case LT{}:
      Con{y, rest}
    case EQ{}:
      rest
    case GT{}:
      Con{y, more(Unit{})}

# xs without the one that is equal to x
def Sorted.cut(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+y, +rest}:
      Sorted.cut.if(A, cmp(x, y), y, rest, u => Sorted.cut(~A, ~cmp, rest, x))

def Sorted.find.if(-A: Data, c: Cmp, y: A, more: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match c:
    case EQ{}:
      Some{y}
    case LT{}:
      None{}
    case GT{}:
      more(Unit{})

# the one of xs that is equal to x
def Sorted.find(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{+y, +rest}:
      Sorted.find.if(A, cmp(x, y), y, u => Sorted.find(~A, ~cmp, rest, x))

# Cells
# -----

# a label, and how many objects use it
type Use is Data:
  Use{k: List<&2, Word(8n)>, c: Nat}

def Use.cmp(a: Use, b: Use) -> Cmp:
  match a b:
    case Use{j, _} Use{k, _}:
      Name.cmp(j, k)

# cs: for the bits of a hash, the labels that have them, in their order; os: all that are
# not the first there, in their order
type Labels is Data:
  Labels{cs: Nm.Trie<List<&2, Use>>, os: List<&2, List<&2, Word(8n)>>}

def Labels.none() -> Labels:
  Labels{Nm.Trie.empty{}, Nil{}}

def Labels.others(ls: Labels) -> List<&2, List<&2, Word(8n)>>:
  match ls:
    case Labels{_, os}:
      os

def Label.cell(h: U32) -> U32:
  U32.and(h, 4194303)

# the labels with the bits c
def Labels.at(ls: Labels, +c: U32) -> List<&2, Use>:
  match ls:
    case Labels{cs, _}:
      Maybe.default(&2, List<&2, Use>, Nm.Trie.find(List<&2, Use>, cs, c, c, Nil{}), Nil{})

def Uses.names(us: List<&2, Use>) -> List<&2, List<&2, Word(8n)>>:
  match us:
    case Nil{}:
      Nil{}
    case Con{Use{k, _}, rest}:
      Con{k, Uses.names(rest)}

# the names after the first one
def Uses.rest(us: List<&2, Use>) -> List<&2, List<&2, Word(8n)>>:
  match us:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Uses.names(rest)

def Names.sets(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      ks
    case Con{j, rest}:
      Sorted.set(~List<&2, Word(8n)>, ~Name.cmp, Names.sets(rest, ks), j)

def Names.cuts(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      ks
    case Con{j, rest}:
      Sorted.cut(~List<&2, Word(8n)>, ~Name.cmp, Names.cuts(rest, ks), j)

# the labels with the bits c are now vs, and were us
def Labels.put(+c: U32, us: List<&2, Use>, +vs: List<&2, Use>, ls: Labels) -> Labels:
  match ls:
    case Labels{cs, os}:
      Labels{Nm.Trie.put(List<&2, Use>, cs, c, c, Nil{}, Some{vs}), Names.sets(Uses.rest(vs), Names.cuts(Uses.rest(us), os))}

def Use.more(u: Maybe<&2, Use>, k: List<&2, Word(8n)>) -> Use:
  match u:
    case Some{Use{_, c}}:
      Use{k, 1n+c}
    case None{}:
      Use{k, 1n}

# us, when one object more uses k
def Uses.more(+us: List<&2, Use>, +k: List<&2, Word(8n)>) -> List<&2, Use>:
  Sorted.set(~Use, ~Use.cmp, us, Use.more(Sorted.find(~Use, ~Use.cmp, us, Use{k, 0n}), k))

def Uses.less.if(u: Maybe<&2, Use>, us: List<&2, Use>, +k: List<&2, Word(8n)>) -> List<&2, Use>:
  match u:
    case Some{Use{_, 1n+(1n+c)}}:
      Sorted.set(~Use, ~Use.cmp, us, Use{k, 1n+c})
    case _:
      Sorted.cut(~Use, ~Use.cmp, us, Use{k, 0n})

# us, when one object less does
def Uses.less(+us: List<&2, Use>, +k: List<&2, Word(8n)>) -> List<&2, Use>:
  Uses.less.if(Sorted.find(~Use, ~Use.cmp, us, Use{k, 0n}), us, k)

def Label.more(+c: U32, k: List<&2, Word(8n)>, +ls: Labels) -> Labels:
  +us = Labels.at(ls, c)
  Labels.put(c, us, Uses.more(us, k), ls)

def Label.less(+c: U32, k: List<&2, Word(8n)>, +ls: Labels) -> Labels:
  +us = Labels.at(ls, c)
  Labels.put(c, us, Uses.less(us, k), ls)

# one object more has the labels of t
def Labels.more(-V: Data, t: Nm.Trie<V>, ls: Labels) -> Labels:
  match t:
    case Nm.Trie.empty{}:
      ls
    case Nm.Trie.node{_, +k, _, lo, hi}:
      Labels.more(V, hi, Labels.more(V, lo, Label.more(Label.cell(Nm.Name.hash(k)), k, ls)))

# one object less does
def Labels.less(-V: Data, t: Nm.Trie<V>, ls: Labels) -> Labels:
  match t:
    case Nm.Trie.empty{}:
      ls
    case Nm.Trie.node{_, +k, _, lo, hi}:
      Labels.less(V, hi, Labels.less(V, lo, Label.less(Label.cell(Nm.Name.hash(k)), k, ls)))

def Label.index.if(here: Bool, i: U32, more: Unit -> U32) -> U32:
  match here:
    case True{}:
      i
    case False{}:
      more(Unit{})

# the number of k: 2^23 and its place in ks, when the place of the first one is i; 0 when it is none
# of them
def Label.index(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +i: U32) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{j, rest}:
      Label.index.if(Sd.Name.is_eq(j, k), U32.or(8388608, i), u => Label.index(rest, k, U32.inc(i)))

def Uses.is_first(us: List<&2, Use>, k: List<&2, Word(8n)>) -> Bool:
  match us:
    case Nil{}:
      False{}
    case Con{Use{j, _}, _}:
      Sd.Name.is_eq(j, k)

# the number of the label k, whose hash is h
def Label.number(h: U32, +k: List<&2, Word(8n)>, +ls: Labels) -> U32:
  +c = Label.cell(h)
  Label.index.if(Uses.is_first(Labels.at(ls, c), k), U32.or(4194304, c), u => Label.index(Labels.others(ls), k, 0))
