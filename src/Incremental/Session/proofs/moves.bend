# The engine: loads and edits as one kind of move
# ===============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ./sets.bend as St
import ./tables.bend as Tb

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

def Move.run(+m: Move, +st: Eg.Engine) -> Eg.Engine:
  Eg.Engine.move(Move.names(m, st), st, Move.defs(m, st), Move.sigs(m, st))

# the engine does these moves
def load.is(+ds: List<&2, Bk.Def>, +st: Eg.Engine) -> {Eg.Engine.load(ds, st) == Move.run(Move.load{ds}, st) : Eg.Engine}:
  {==}

def edit.is(+es: List<&2, Inc.DefDelta>, +st: Eg.Engine) -> {Eg.Engine.edit(es, st) == Move.run(Move.edit{es}, st) : Eg.Engine}:
  {==}

# a def whose name is not among those of the move stays
def move.out(m: Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +o: St.Out(Move.names(m, st), k)) -> {Nm.Trie.get(Bk.Def, k, Move.defs(m, st)) == Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st)) : Maybe<&2, Bk.Def>}:
  match m:
    case Move.load{+ds}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st)), Tb.defs.none(ds, Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}), k, o),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st)), None{}, Tb.trie.none(Bk.Def, Eg.Engine.defs(st), Nil{}, k, Tb.names.after(ds, Eg.Trie.names(Bk.Def, Eg.Engine.defs(st), Nil{}), k, o))))
    case Move.edit{+es}:
      Tb.edit.out(es, Eg.Engine.defs(st), k, o)

def edit.sigs(b: Bool, +es: List<&2, Inc.DefDelta>, +t: Nm.Trie<Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Eg.Edits.names(es), k) == b : Bool}, h: {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, t)) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(Eg.Edits.names(es), Eg.Defs.edit(es, t), sg)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t))) : Maybe<&2, Nv.Sig>}:
  match b:
    case True{}:
      Tb.redo.in(Eg.Edits.names(es), Eg.Defs.edit(es, t), sg, k, e)
    case False{}:
      %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Eg.Sigs.redo(Eg.Edits.names(es), Eg.Defs.edit(es, t), sg)), Nm.Trie.get(Nv.Sig, k, sg), Tb.redo.out(Eg.Edits.names(es), Eg.Defs.edit(es, t), sg, k, e)) :
        {_ == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t))) : Maybe<&2, Nv.Sig>}
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Eg.Defs.edit(es, t)), Nm.Trie.get(Bk.Def, k, t), Tb.edit.out(es, t, k, e)) : {Nm.Trie.get(Nv.Sig, k, sg) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
      h

# the signature of each name is right after a move when it was right before
def move.sigs(m: Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, h: {Nm.Trie.get(Nv.Sig, k, Bd.Known.sigs(Eg.Engine.known(st))) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Eg.Engine.defs(st))) : Maybe<&2, Nv.Sig>}) ->
  {Nm.Trie.get(Nv.Sig, k, Move.sigs(m, st)) == Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Move.defs(m, st))) : Maybe<&2, Nv.Sig>}:
  match m:
    case Move.load{+ds}:
      Tb.sigs.fresh(ds, k)
    case Move.edit{+es}:
      edit.sigs(Eg.Names.has(Eg.Edits.names(es), k), es, Eg.Engine.defs(st), Bd.Known.sigs(Eg.Engine.known(st)), k, {==}, h)
