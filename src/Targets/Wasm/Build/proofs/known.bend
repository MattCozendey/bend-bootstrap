# Build: what an object depends on
# ================================
#
# An object of a def depends on the signatures of the names in its term, and on the
# Iface of the names in its scope and of the def itself.

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Prims/impl.bend as Pm
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../../Compiler/Build/proofs/code.bend as Co
import ../../../../Compiler/Build/proofs/scope.bend as Sc
import ../impl.bend as Bui
import ../../Object/impl.bend as Ob
import ../../../shared/walk.bend as Wk

# FACT: the Iface of a def comes from the signatures of the names in its term, and
# from what Prims says of it
def iface.same(+fd: Bool, +d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g), p: {Pm.Prims.at(t, Bd.Def.name(d)) == Pm.Prims.at(u, Bd.Def.name(d)) : Maybe<&2, Pm.Prim>}) ->
  {Bd.Def.iface(~Tune.limits(), fd, f, t, d) == Bd.Def.iface(~Tune.limits(), fd, g, u, d) : Bd.Iface}:
  %Co.whole.same(fd, d, f, g, h) : {Bd.Def.iface(~Tune.limits(), fd, f, t, d) == Bd.Iface.of(Fc.Def.info(~Tune.limits(), d, x => _, Pm.Prims.at(u, Bd.Def.name(d))), d) : Bd.Iface}
  %p : {Bd.Def.iface(~Tune.limits(), fd, f, t, d) == Bd.Iface.of(Fc.Def.info(~Tune.limits(), d, x => Bd.Def.code(fd, f, d), _), d) : Bd.Iface}
  {==}

# FACT: the same for an object. a, b: two maps with the Iface of the defs. q: our solver
# found the same (fd, gd), on which the code depends (Bd.Def.code)
def out.same(+s: Nt.Side, +n: Nat, +d: Bk.Def, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +a: Nm.Trie<Bd.Iface>, +b: Nm.Trie<Bd.Iface>, +fd: Bool, +gd: Bool, h: K.Same(Nv.Sig, Bd.Def.names(d), f, g),
  e: K.Same(Bd.Iface, Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), a)), a, b), i: {Nm.Trie.get(Bd.Iface, Bd.Def.name(d), a) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d), b) : Maybe<&2, Bd.Iface>}, q: {fd == gd : Bool}) ->
  {Bui.Known.out(Bd.Known{n, f, a, fd}, s, d) == Bui.Known.out(Bd.Known{n, g, b, gd}, s, d) : Wk.Out<Ob.Obj>}:
  %q : {Bui.Known.out(Bd.Known{n, f, a, fd}, s, d) == Bui.Known.out(Bd.Known{n, g, b, _}, s, d) : Wk.Out<Ob.Obj>}
  %Co.whole.same(fd, d, f, g, h) :
    {Bui.Known.out(Bd.Known{n, f, a, fd}, s, d) == Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, Bd.Side.opt(~Tune.limits(), s, n, Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), b)), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), b)), _), Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), b))) : Wk.Out<Ob.Obj>}
  %i :
    {Bui.Known.out(Bd.Known{n, f, a, fd}, s, d) == Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, Bd.Side.opt(~Tune.limits(), s, n, Bd.Scope.infos(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), b)), Bd.Iface.info(_), Bd.Def.code(fd, f, d)), Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), b))) : Wk.Out<Ob.Obj>}
  %Sc.of.same(~Tune.limits(), Bd.Def.names(d), a, b, e) :
    {Bui.Known.out(Bd.Known{n, f, a, fd}, s, d) == Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, Bd.Side.opt(~Tune.limits(), s, n, Bd.Scope.infos(_), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), a)), Bd.Def.code(fd, f, d)), Bd.Scope.names(_)) : Wk.Out<Ob.Obj>}
  {==}

# the functions that start a program come from the def main in the same way
def start.same(+n: Nat, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +a: Nm.Trie<Bd.Iface>, +b: Nm.Trie<Bd.Iface>, +fd: Bool, +gd: Bool, h: {Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), f) == Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), g) : Maybe<&2, Nv.Sig>}) -> {Bd.Start.funs(Bd.Known{n, f, a, fd}) == Bd.Start.funs(Bd.Known{n, g, b, gd}) : List<&2, Nt.Fun>}:
  %Co.start.same(Pg.Program.name.main(), f, g, h) :
    {Bd.Start.funs(Bd.Known{n, f, a, fd}) == Sl.Home.funs(~Tune.limits(), Fa.Start.flat(Rt.Rt.start(), Nm.Trie.empty{}, _)) : List<&2, Nt.Fun>}
  {==}
