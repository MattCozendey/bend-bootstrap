# Build: the start of a program needs no facts
# ============================================
#
# The code that starts a program names main, but it does not call it with arguments. Only such
# a call asks what is known of a def (Fa.Place.args).

import Base
import ../../shared.bend as Cfg
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Select/impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Bd

# the code that Nv.Book.start gives when g is what is known of the type of the def k
def Code(+k: List<&2, Word(8n)>, g: Maybe<&2, Nv.Sig>) -> Cd.Code:
  Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(Nv.Ref.out(k, g))}}

def flat.is(g: Maybe<&2, Nv.Sig>, +u: Nat, +k: List<&2, Word(8n)>, -ns: Nm.Trie<Fc.Info>) -> {Fa.Start.flat(u, Nm.Trie.empty{}, Code(k, g)) == Fa.Start.flat(u, ns, Code(k, g)) : List<&2, Fl.Block>}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

def start.is(+u: Nat, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, -ns: Nm.Trie<Fc.Info>) -> {Fa.Start.flat(u, Nm.Trie.empty{}, Nv.Book.start(sg, k)) == Fa.Start.flat(u, ns, Nv.Book.start(sg, k)) : List<&2, Fl.Block>}:
  flat.is(Nm.Trie.get(Nv.Sig, k, sg), u, k, ns)

def flat.closed(~limits: Cfg.Limits, g: Maybe<&2, Nv.Sig>, +u: Nat, +k: List<&2, Word(8n)>) ->
  {Sl.Blocks.sel(Fa.Start.flat(u, Nm.Trie.empty{}, Code(k, g))) == Sl.Home.funs(~limits, Fa.Start.flat(u, Nm.Trie.empty{}, Code(k, g))) : List<&2, Nt.Fun>}:
  match g:
    case Some{Nv.Sig.fun{_}}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case None{}:
      {==}

# FACT: the functions that start a program are those of the same code with any facts
def funs.is(~limits: Cfg.Limits, kn: Bd.Known, -ns: Nm.Trie<Fc.Info>) -> {Bd.Start.funs(kn) == Sl.Home.funs(~limits, Fa.Start.flat(Rt.Rt.start(), ns, Nv.Book.start(Bd.Known.sigs(kn), Pg.Program.name.main()))) : List<&2, Nt.Fun>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      %start.is(Rt.Rt.start(), sg, Pg.Program.name.main(), ns) : {Bd.Start.funs(Bd.Known{n, sg, ifs, fd}) == Sl.Home.funs(~limits, _) : List<&2, Nt.Fun>}
      flat.closed(~limits, Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), sg), Rt.Rt.start(), Pg.Program.name.main())
