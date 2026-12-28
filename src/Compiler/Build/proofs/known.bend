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

# the code of a def, whatever our solver found (fd), depends only on the signatures of its names
def code.fd(fd: Bool, d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g)) -> {Bd.Def.code(fd, f, d) == Bd.Def.code(fd, g, d) : Cd.Def}:
  match fd:
    case True{}:
      Equal.cong(Cd.Def, Cd.Def, c => Cd.Def.whole(c), Nv.Def.code(f, d), Nv.Def.code(g, d), Co.code.same(d, f, g, h))
    case False{}:
      Co.code.same(d, f, g, h)

# FACT: the Iface of a def comes from the signatures of the names in its term, from what
# Prims says of it, and from what our solver found (fd)
def iface.same(+fd: Bool, +d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g), p: {Pm.Prims.at(t, Bd.Def.name(d)) == Pm.Prims.at(u, Bd.Def.name(d)) : Maybe<&2, Pm.Prim>}) ->
  {Bd.Def.iface(fd, f, t, d) == Bd.Def.iface(fd, g, u, d) : Bd.Iface}:
  %code.fd(fd, d, f, g, h) : {Bd.Def.iface(fd, f, t, d) == Bd.Iface.of(Fc.Def.info(d, x => _, Pm.Prims.at(u, Bd.Def.name(d))), d) : Bd.Iface}
  %p : {Bd.Def.iface(fd, f, t, d) == Bd.Iface.of(Fc.Def.info(d, x => Bd.Def.code(fd, f, d), _), d) : Bd.Iface}
  {==}

# FACT: the same for an object. a, b: two maps with the Iface of the defs; fd: what our
# solver found
def out.same(+s: Nt.Side, +n: Nat, +d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +a: Nm.Trie<Bd.Iface>, +b: Nm.Trie<Bd.Iface>, +fd: Bool, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g),
  e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), a)), a, b), i: {Nm.Trie.get(Bd.Iface, Bd.Def.name(d), a) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d), b) : Maybe<&2, Bd.Iface>}) ->
  {Bd.Known.out(Bd.Known{n, f, a, fd}, s, d) == Bd.Known.out(Bd.Known{n, g, b, fd}, s, d) : Bd.Out}:
  %code.fd(fd, d, f, g, h) :
    {Bd.Known.out(Bd.Known{n, f, a, fd}, s, d) == Bd.Out.of(Bd.Side.opt(s, n, Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), b)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), b)), _), Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), b))) : Bd.Out}
  %i :
    {Bd.Known.out(Bd.Known{n, f, a, fd}, s, d) == Bd.Out.of(Bd.Side.opt(s, n, Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), b)), Bd.Iface.info(_), Bd.Def.code(fd, f, d)), Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), b))) : Bd.Out}
  %Sc.of.same(Bd.Def.names(d), a, b, e) :
    {Bd.Known.out(Bd.Known{n, f, a, fd}, s, d) == Bd.Out.of(Bd.Side.opt(s, n, Bd.Scope.infos(_), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), a)), Bd.Def.code(fd, f, d)), Bd.Scope.names(_)) : Bd.Out}
  {==}

# the functions that start a program come from the def main in the same way
def start.same(+n: Nat, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +a: Nm.Trie<Bd.Iface>, +b: Nm.Trie<Bd.Iface>, +fd: Bool, +gd: Bool, h: {Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), f) == Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), g) : Maybe<&2, Nv.Sig>}) -> {Bd.Start.funs(Bd.Known{n, f, a, fd}) == Bd.Start.funs(Bd.Known{n, g, b, gd}) : List<&2, Nt.Fun>}:
  %Co.start.same(Pg.Program.name.main(), f, g, h) :
    {Bd.Start.funs(Bd.Known{n, f, a, fd}) == Sl.Home.funs(Fa.Start.flat(Rt.Rt.start(), Nm.Trie.empty{}, _)) : List<&2, Nt.Fun>}
  {==}
