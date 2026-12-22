# Build: what an object depends on
# ================================
#
# An object of a def depends on the signatures of the names in its term, and on the
# Iface of the names in its scope and of the def itself.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Prims/impl.bend as Pm
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Select/impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Bd
import ./kit.bend as K
import ./code.bend as Co
import ./scope.bend as Sc

# FACT: the Iface of a def comes from the signatures of the names in its term, and
# from what Prims says of it
def iface.same(+d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g), p: {Pm.Prims.at(t, Bd.Def.name(d)) == Pm.Prims.at(u, Bd.Def.name(d)) : Maybe<&2, Pm.Prim>}) ->
  {Bd.Def.iface(f, t, d) == Bd.Def.iface(g, u, d) : Bd.Iface}:
  %Co.code.same(d, f, g, h) : {Bd.Def.iface(f, t, d) == Bd.Iface.of(Fc.Def.info(d, x => _, Pm.Prims.at(u, Bd.Def.name(d))), d) : Bd.Iface}
  %p : {Bd.Def.iface(f, t, d) == Bd.Iface.of(Fc.Def.info(d, x => Nv.Def.code(f, d), _), d) : Bd.Iface}
  {==}

# FACT: the same for an object. a, b: two maps with the Iface of the defs
def out.same(+s: Nt.Side, +n: Nat, +d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +a: Nm.Trie<Bd.Iface>, +b: Nm.Trie<Bd.Iface>, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g),
  e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), a)), a, b), i: {Nm.Trie.get(Bd.Iface, Bd.Def.name(d), a) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d), b) : Maybe<&2, Bd.Iface>}) ->
  {Bd.Known.out(Bd.Known{n, f, a}, s, d) == Bd.Known.out(Bd.Known{n, g, b}, s, d) : Bd.Out}:
  %Co.code.same(d, f, g, h) :
    {Bd.Known.out(Bd.Known{n, f, a}, s, d) == Bd.Out.of(Bd.Side.opt(s, n, Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), b)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), b)), _), Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), b))) : Bd.Out}
  %i :
    {Bd.Known.out(Bd.Known{n, f, a}, s, d) == Bd.Out.of(Bd.Side.opt(s, n, Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), b)), Bd.Iface.info(_), Nv.Def.code(f, d)), Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), b))) : Bd.Out}
  %Sc.of.same(Bd.Def.names(d), a, b, e) :
    {Bd.Known.out(Bd.Known{n, f, a}, s, d) == Bd.Out.of(Bd.Side.opt(s, n, Bd.Scope.infos(_), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), a)), Nv.Def.code(f, d)), Bd.Scope.names(_)) : Bd.Out}
  {==}

# the functions that start a program come from the def main in the same way
def start.same(+n: Nat, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +a: Nm.Trie<Bd.Iface>, +b: Nm.Trie<Bd.Iface>, h: {Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), f) == Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), g) : Maybe<&2, Nv.Sig>},
  e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.of([Pg.Program.name.main()], a)), a, b)) -> {Bd.Start.funs(Bd.Known{n, f, a}) == Bd.Start.funs(Bd.Known{n, g, b}) : List<&2, Nt.Fun>}:
  %Co.start.same(Pg.Program.name.main(), f, g, h) :
    {Bd.Start.funs(Bd.Known{n, f, a}) == Sl.Blocks.funs(Fa.Start.flat(Rt.Rt.start(), Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], b)), _)) : List<&2, Nt.Fun>}
  %Sc.of.same([Pg.Program.name.main()], a, b, e) :
    {Bd.Start.funs(Bd.Known{n, f, a}) == Sl.Blocks.funs(Fa.Start.flat(Rt.Rt.start(), Bd.Scope.infos(_), Nv.Book.start(f, Pg.Program.name.main()))) : List<&2, Nt.Fun>}
  {==}
