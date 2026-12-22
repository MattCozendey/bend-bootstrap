# compiler: the bytes of a book and its size
# ==========================================
#
# Book.read makes one node, or one unit of a variable's index, of a token of two bytes at
# most, and each token of a book is somewhere in its data form.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Build/program.bend as Pr

# LAW: the data form of a book has a node for each byte
law book.size:
  for +p: List<&2, Word(8n)>
  for +ds: List<&2, Bk.Def>
  for read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  {Nat.is_le(List.length(&2, Word(8n), p), Pg.Form.size.defs(ds)) == True{} : Bool}

# LAW: a book has two bytes for each of its nodes
law book.nodes:
  for +p: List<&2, Word(8n)>
  for +ds: List<&2, Bk.Def>
  for read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}
  {Nat.is_le(Nat.mul(2n, Pr.Book.nodes(ds)), List.length(&2, Word(8n), p)) == True{} : Bool}
