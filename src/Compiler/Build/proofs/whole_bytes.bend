# Build: the bytes of a whole value
# =================================
#
# The term of the whole of a value is the whole of its term: Quan.whole on each pair. And what bytes.found
# (./whole.bend) asks of the found book es: it has the defs of the start (F.Start.defs) under their names.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../Facts/impl.bend as F
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Code/proofs/whole.bend as W

# t with Quan.whole on each of its pairs
def Term.whole(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(a), Term.whole(b)}
    case t0:
      t0

def of.all(v: Cd.Val) -> {Sp.Term.of(W.Val.all(v)) == Term.whole(Sp.Term.of(v)) : Bk.Term}:
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, Sp.Term.of(W.Val.all(a)), Term.whole(Sp.Term.of(a)), of.all(a)) : {Bk.Term.Tup{Cd.Quan.whole(q), _, Sp.Term.of(W.Val.all(b))} == Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(Sp.Term.of(a)), Term.whole(Sp.Term.of(b))} : Bk.Term}
      %Equal.sym(Bk.Term, Sp.Term.of(W.Val.all(b)), Term.whole(Sp.Term.of(b)), of.all(b)) : {Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(Sp.Term.of(a)), _} == Bk.Term.Tup{Cd.Quan.whole(q), Term.whole(Sp.Term.of(a)), Term.whole(Sp.Term.of(b))} : Bk.Term}
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# the defs of the start that make the bytes (F.Start.defs) are the defs of their names in es
type Starts<-es: List<&2, Bk.Def>> is Data:
  Starts{
    nil: {Ev.Book.get(es, F.Name.own(Pg.Program.name.nil())) == Some{F.Def.own(Pg.Program.name.nil(), F.Type.bytes(), Pg.Program.ctor(Pg.Program.name.nil(), []))} : Maybe<Bk.Def>},
    t1: {Ev.Book.get(es, F.Name.own(Pg.Program.name.true())) == Some{F.Def.own(Pg.Program.name.true(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(True{}))} : Maybe<Bk.Def>},
    f1: {Ev.Book.get(es, F.Name.own(Pg.Program.name.false())) == Some{F.Def.own(Pg.Program.name.false(), Bk.Term.Ref{F.Name.bool()}, Pg.Program.bit(False{}))} : Maybe<Bk.Def>},
    wnil: {Ev.Book.get(es, F.Name.own(Pg.Program.name.wnil())) == Some{F.Def.own(Pg.Program.name.wnil(), F.Type.word(F.Term.of_nat(0n)), Pg.Program.ctor(Pg.Program.name.wnil(), []))} : Maybe<Bk.Def>},
    wcon: {Ev.Book.get(es, F.Name.own(Pg.Program.name.wcon())) == Some{F.Def.wcon()} : Maybe<Bk.Def>},
    con: {Ev.Book.get(es, F.Name.own(Pg.Program.name.con())) == Some{F.Def.con()} : Maybe<Bk.Def>}
  }
