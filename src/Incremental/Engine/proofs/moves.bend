# The engine: loads and edits as one kind of move
# ===============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ./sets.bend as St
import ./tables.bend as Tb
import ../../../Shared/proofs/split.bend as By
import ../../../Compiler/Drive/proofs/terms.bend as Te

type Move is Data:
  Move.load{ds: List<&2, Bk.Def>}
  Move.edit{es: List<&2, Inc.DefDelta>}

# the names that may get another def, the defs after the move, and their
# signatures
def Move.names(m: Move, st: Eg.Engine) -> List<&2, List<&2, Word(8n)>>:
  match m:
    case Move.load{ds}:
      Eg.Defs.names(ds, Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}))
    case Move.edit{es}:
      Eg.Edits.names(es)

def Move.defs(m: Move, st: Eg.Engine) -> Nm.Trie<Bk.Def>:
  match m:
    case Move.load{ds}:
      Bd.Defs.of(ds)
    case Move.edit{es}:
      Eg.Defs.edit(es, Eg.Engine.defs(st))

def Move.sigs(m: Move, +st: Eg.Engine) -> Nm.Trie<Nv.Sig>:
  match m:
    case Move.load{ds}:
      Nv.Sigs.of(ds)
    case Move.edit{+es}:
      Eg.Sigs.redo(Eg.Edits.names(es), Eg.Defs.edit(es, Eg.Engine.defs(st)), Bd.Known.sigs(Eg.Engine.known(st)))

def Move.types(m: Move, st: Eg.Engine) -> Nm.Trie<Bk.Def>:
  match m:
    case Move.load{ds}:
      Fx.Defs.of(ds)
    case Move.edit{es}:
      Eg.Types.edit(es, Eg.Engine.types(st))

def Move.run(+m: Move, +st: Eg.Engine) -> Eg.Engine:
  Eg.Engine.move(Move.names(m, st), st, Move.defs(m, st), Move.sigs(m, st), Move.types(m, st))

# a def whose name is not among those of the move stays
def move.out(m: Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +o: St.Out(Move.names(m, st), k)) -> {Nm.Trie.get(Bk.Def, k, Move.defs(m, st)) == Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st)) : Maybe<&2, Bk.Def>}:
  match m:
    case Move.load{+ds}:
      +t1 = Eg.Engine.defs(st)
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t1), None{}, Tb.trie.none(Bk.Def, t1, Nil{}, k, Tb.names.after(ds, Eg.Trie.names(Bk.Def, t1, Nil{}), k, o))) : {Te.get.of(k, ds) == _ : Maybe<&2, Bk.Def>}
      Tb.defs.none(ds, Eg.Trie.names(Bk.Def, t1, Nil{}), k, o)
    case Move.edit{+es}:
      Tb.edit.out(es, Eg.Engine.defs(st), k, o)

# the signature of each name is right after a move when it was right before
def move.sigs(m: Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(Eg.Engine.known(st))) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st))) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Move.sigs(m, st)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Move.defs(m, st))) : Maybe<&2, Nv.Sig>}:
  match m:
    case Move.load{+ds}:
      Tb.sigs.fresh(ds, k)
    case Move.edit{+es}:
      +t5 = Eg.Edits.names(es)
      +t2 = Bd.Known.sigs(Eg.Engine.known(st))
      +t1 = Eg.Defs.edit(es, Eg.Engine.defs(st))
      -t4 = Nm.Trie.get(Bk.Def, k, t1)
      -t3 = Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(t5, t1, t2))
      By.bool.of(Sd.Names.has(t5, k), b => {t3 == Eg.Sig.of(t4) : Maybe<&2, Nv.Sig>}, +e => Tb.redo.in(t5, t1, t2, k, e), +e => (%Equal.sym(Maybe<&2, Nv.Sig>, t3, Nm.Trie.get(Nv.Sig, k, t2), Tb.redo.out(t5, t1, t2, k, e)) : {_ == Eg.Sig.of(t4) : Maybe<&2, Nv.Sig>}; %Equal.sym(Maybe<&2, Bk.Def>, t4, Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st)), Tb.edit.out(es, Eg.Engine.defs(st), k, e)) : {Nm.Trie.get(Nv.Sig, k, t2) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}; h))
