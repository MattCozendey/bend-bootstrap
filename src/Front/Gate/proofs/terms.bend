# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../../../Theory/live.bend as Li
import ../../../Eval/impl.bend as Im2
import ../../../Compiler/Facts/impl.bend as Im3
import ../../../Compiler/Names/impl.bend as Im4
import ../fast.bend as Fa

def order.empty(ds: List<&2, Im.Def>) -> Bool:
  Fa.Defs.order(ds, Im4.Trie.empty{})

def marks.empty(used: List<&2, Im.Def>) -> Im4.Trie<Bool>:
  Fa.Defs.marks(used, Im4.Trie.empty{})

def or.turn(+k: List<&2, Word(8n)>, +rest: List<&2, Im.Def>, o: Bool) -> Bool:
  Bool.or(Im3.Name.ends(k), Bool.or(Im3.Defs.turn(rest, o), Im3.Defs.own_turn(rest, Im3.Name.is_own(k))))

def or_else.live(q: Im.Quan, x: Im.Term, gS: Li.Guard) -> Bool:
  Li.Bool.or_else(Bool.not(Im2.Quan.live(q)), u => Li.Term.live(x, gS, True{}))

