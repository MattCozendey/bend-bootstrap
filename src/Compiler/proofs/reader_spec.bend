# compiler: the bytes of a book and its size
# ==========================================
#
# Book.read makes one node, or one unit of a variable's index, of a token of two bytes at
# most, and each token of a book is somewhere in its data form.

import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Build/impl.bend as Bd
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

# LAWS: Build counts the bytes of a book right, up to 2^26
law few.yes:
  for +p: List<&2, Word(8n)>
  for few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}
  {Nat.is_lt(List.length(&2, Word(8n), p), U32.to_nat(67108864)) == True{} : Bool}

law few.no:
  for +p: List<&2, Word(8n)>
  for many: {Bd.Bytes.are_few(p, 0) == False{} : Bool}
  {Nat.is_le(U32.to_nat(67108864), List.length(&2, Word(8n), p)) == True{} : Bool}
