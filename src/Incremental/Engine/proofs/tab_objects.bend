# The engine: its interfaces and objects are those of its defs
# =============================================================

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/known.bend as Kn
import ../core.bend as Co
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./entries.bend as En
import ./diff.bend as Df
import ./prims.bend as Pr
import ./ifaces.bend as If
import ./again.bend as Ag
import ./picks.bend as Pk
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_names.bend as Na
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/shared.bend as Cfg

# Signatures of the names in a term
# ---------------------------------

# names that the set of other signatures misses have the same signatures
def local.sigs(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +u: {Co.Picked.misses(xs, Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) == True{} : Bool}) -> K.Same(Nv.Sig, xs, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +o = Kt.not.t(Co.Picked.has(Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j), Kt.and.l(Bool.not(Co.Picked.has(Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j)), Co.Picked.misses(rest, Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), u))
      Tuple{Ag.sig.stays(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j, (%St.picked.has(Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j, K.p2.snd(St.Good(Co.Diff.defs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), St.Good(Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Ag.found.goods(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) : {_ == False{} : Bool}; o : St.Out(Df.Ss(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j)), Hi.sigs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, j)),
        local.sigs(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, m, K.and.r(Bool.not(Co.Picked.has(Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j)), Co.Picked.misses(rest, Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), u))}

# the names xs in the term of k have the same signatures, when k is not done again
def sigs.agree(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +k: List<&2, Word(8n)>, +o: St.Out(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +s: St.Sub(xs, Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))) ->
  K.Same(Nv.Sig, xs, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +p = {K.p2.fst(St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j), St.Sub(rest, Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k))), s) : St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j)}
      +r = Hi.users.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, j, Na.term.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, j, p))
      Tuple{Ag.sig.stays(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j, Ag.not.in(Co.Names.has(Df.Ss(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), j), Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), x => Ag.again.sig(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j, k, x, p, r), o), Hi.sigs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, j)),
        sigs.agree(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, m, k, o, K.p2.snd(St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), j), St.Sub(rest, Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k))), s))}

# Interfaces
# ----------

def iface.local(~lim: Cfg.Limits, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +fd: Bool, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Co.Def.names(d), f, g), p: {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}) ->
  {Co.Iface.of(~lim, d, fd, f, t) == Co.Iface.of(~lim, d, fd, g, u) : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      Equal.cong(Bd.Iface, Maybe<&2, Bd.Iface>, x => Some{x}, Bd.Def.iface(~lim, fd, f, t, d0), Bd.Def.iface(~lim, fd, g, u, d0),
        Kn.iface.same(~lim, fd, d0, f, g, t, u, h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Pm.Prims.at(t, _) == Pm.Prims.at(u, _) : Maybe<&2, Pm.Prim>}; p : {Pm.Prims.at(t, Bd.Def.name(d0)) == Pm.Prims.at(u, Bd.Def.name(d0)) : Maybe<&2, Pm.Prim>})))
    case None{}:
      {==}

# whether the Iface of k is the one of its def
def Iface.right(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, st: Co.Engine<TR, TO, TL>, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Bd.Iface, j, Ag.Ifs(TR, TO, TL, s)) == Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, s, j), Bd.Known.found(Co.Engine.known(TR, TO, TL, s)), Ag.Sigs(TR, TO, TL, s), Co.Engine.defs(TR, TO, TL, s)) : Maybe<&2, Bd.Iface>}

def ifs.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +k: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k) == b : Bool}, +ih: Iface.right(~lim, ~TR, ~TO, ~TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)) -> Iface.right(~lim, ~TR, ~TO, ~TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k):
  match b:
    case True{}:
      If.redo.in(~lim, Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Ifaces{Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nil{}}, k, e, Ag.again.once(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ih, u => local.sigs(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Def.names(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), h, n, m, u))
    case False{}:
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))),
        If.redo.out(~lim, Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Same(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Ifaces{Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nil{}}, k, e)) :
        {_ == Co.Iface.of(~lim, Nm.Trie.get(Bk.Def, k, Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) : Maybe<&2, Bd.Iface>}
      %Ag.def.stays(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), k), Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), x => Ag.again.def(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, x), e)) :
        {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Co.Iface.of(~lim, _, Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) : Maybe<&2, Bd.Iface>}
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), ih,
       Equal.trans(Maybe<&2, Bd.Iface>, Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.fd.stays(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), e),
        iface.local(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), k, Hi.named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), sigs.agree(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), h, n, m, k, e, St.sub.refl(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))), Pr.at.same(Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, Na.looked.stay(TR, TO, TL, Co.Prims.names(Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, e, St.sub.refl(Co.Prims.names(Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k)), Na.looks.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k))))))

# FACT: each Iface is the one of its def
def ifs.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>) -> Iface.right(~lim, ~TR, ~TO, ~TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      ifs.move(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), rest, n, m, k, {==}, ifs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = ifs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k)
      Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Co.Iface.of(~lim, Nm.Trie.get(Bk.Def, k, ds), Bd.Known.found(kn), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Co.Iface.of(~lim, Nm.Trie.get(Bk.Def, k, ds), Bd.Known.found(kn), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, ifs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))

# Objects
# -------

# the def of each home of hs has one of the names ks
def Homed(hs: List<&2, Nt.Home>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{_, +k}, rest}:
      K.P2(St.In(ks, k), Homed(rest, ks))
    case Con{Nt.Home.rt{}, rest}:
      Homed(rest, ks)

# the object o comes from some of the names ks, and names no others
def Uses(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(St.Sub(Wk.Out.names(TO, o), ks), Homed(hom(Wk.Out.obj(TO, o)), ks))

# whether the object x is what m says, and uses only the names ks
def Right(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, x: Maybe<&2, Wk.Out<TO>>, -m: Maybe<&2, Wk.Out<TO>>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match x:
    case Some{+o}:
      K.P2({Some{o} == m : Maybe<&2, Wk.Out<TO>>}, Uses(~TO, ~hom, o, ks))
    case None{}:
      Unit

def Object.right(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, st: Co.Engine<TR, TO, TL>, k: List<&2, Word(8n)>, s: Nt.Side) -> Data:
  +t = st
  +j = k
  +r = s
  Right(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, t, j), r), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, t, r, j), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, t, j)))

def right.move(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, x: Maybe<&2, Wk.Out<TO>>, -y: Maybe<&2, Wk.Out<TO>>, +m: Maybe<&2, Wk.Out<TO>>, +w: Maybe<&2, Wk.Out<TO>>, +ks: List<&2, List<&2, Word(8n)>>, ex: {y == x : Maybe<&2, Wk.Out<TO>>}, r: Right(~TO, ~hom, x, m, ks),
  f: @+o: Wk.Out<TO> -> {y == Some{o} : Maybe<&2, Wk.Out<TO>>} -> {Some{o} == m : Maybe<&2, Wk.Out<TO>>} -> St.Sub(Wk.Out.names(TO, o), ks) -> {m == w : Maybe<&2, Wk.Out<TO>>}) -> Right(~TO, ~hom, x, w, ks):
  match x:
    case Some{+o}:
      (+e, +u) = r
      Tuple{Equal.trans(Maybe<&2, Wk.Out<TO>>, Some{o}, m, w, e, f(o, ex, e, K.p2.fst(St.Sub(Wk.Out.names(TO, o), ks), Homed(hom(Wk.Out.obj(TO, o)), ks), u))), u}
    case None{}:
      Unit{}

# a name i that the object o of the def k comes from has the same Iface, when the object is not
# dropped. wide: whether the engine looks at the object itself; uses: whether k uses a name
# with another Iface
def stays.if(-R: Data, -O: Data, -L: Data, uses: Bool, +st: Co.Engine<R, O, L>, +ks: List<&2, List<&2, Word(8n)>>, +cs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Wk.Out<O>, +i: List<&2, Word(8n)>, +eo: {Co.Entry.out(O, Ag.Entry.at(R, O, L, st, k), s) == Some{o} : Maybe<&2, Wk.Out<O>>}, +n: St.In(Wk.Out.names(O, o), i),
  eu: {Co.Names.has(ks, k) == uses : Bool}, +c: St.Out(Co.Names.hit(O, ks, Co.Picked.of(cs), Co.Engine.entries(R, O, L, st)), k), f: St.In(cs, i) -> St.In(ks, k)) -> St.Out(cs, i):
  match uses:
    case True{}:
      Ag.not.in(Co.Names.has(cs, i), Co.Names.has(Co.Names.hit(O, ks, Co.Picked.of(cs), Co.Engine.entries(R, O, L, st)), k), x => Pk.hit.here(O, ks, Co.Picked.of(cs), Co.Engine.entries(R, O, L, st), k, eu, Pk.entry.hit(O, Ag.Entry.at(R, O, L, st, k), s, o, Co.Picked.of(cs), i, eo, n, Ag.picked.in(Co.Picked.of(cs), i, St.of.good(cs), St.of.here(cs, i, x)))), c)
    case False{}:
      Ag.not.in(Co.Names.has(cs, i), Co.Names.has(ks, k), f, eu)

def iface.stays(-R: Data, -O: Data, -L: Data, wide: Bool, +st: Co.Engine<R, O, L>, +ks: List<&2, List<&2, Word(8n)>>, +cs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Wk.Out<O>, +i: List<&2, Word(8n)>, +eo: {Co.Entry.out(O, Ag.Entry.at(R, O, L, st, k), s) == Some{o} : Maybe<&2, Wk.Out<O>>}, +n: St.In(Wk.Out.names(O, o), i),
  +c: St.Out(Co.Names.dropped(O, wide, ks, cs, Co.Engine.entries(R, O, L, st)), k), f: St.In(cs, i) -> St.In(ks, k)) -> St.Out(cs, i):
  match wide:
    case False{}:
      Ag.not.in(Co.Names.has(cs, i), Co.Names.has(ks, k), f, c)
    case True{}:
      stays.if(R, O, L, Co.Names.has(ks, k), st, ks, cs, k, s, o, i, eo, n, {==}, c, f)

# the names xs that the object o of the def k comes from have the same Iface, when it is not
# dropped
def ifs.agree(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Wk.Out<TO>, +eo: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}, +c: St.Out(Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k),
  +u: St.Sub(xs, Wk.Out.names(TO, o)), +q: St.Sub(xs, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))) ->
  K.Same(Bd.Iface, xs, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Ifaces.trie(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +st = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)
      +r = Hi.users.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, j, K.p2.fst(St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), j), St.Sub(rest, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k))), q))
      Tuple{Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Co.Ifaces.trie(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, st))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(TR, TO, TL, st)),
          If.redo.changed(~lim, Ag.Again(TR, TO, TL, m, st), Co.Engine.defs(TR, TO, TL, st), Mv.Move.defs(TR, TO, TL, m, st), Ag.Fd(TR, TO, TL, m, st), Ag.Same(TR, TO, TL, m, st), Mv.Move.sigs(TR, TO, TL, m, st), Co.Diff.sigs(Ag.Found(TR, TO, TL, m, st)), Co.Ifaces{Ag.Ifs(TR, TO, TL, st), Nil{}}, j, iface.stays(TR, TO, TL, Co.Engine.is_wide(TR, TO, TL, st), st, Ag.Marked(~lim, ~TR, ~TO, ~TL, m, st), Co.Ifaces.changed(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, st)), k, s, o, j, eo, K.p2.fst(St.In(Wk.Out.names(TO, o), j), St.Sub(rest, Wk.Out.names(TO, o)), u), c, x => Us.all.here(Co.Ifaces.changed(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, st)), Co.Engine.users(TR, TO, TL, st), Co.Picked.empty(), j, k, St.good.empty(), x, r)))),
        ifs.agree(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, m, k, s, o, eo, c, K.p2.snd(St.In(Wk.Out.names(TO, o), j), St.Sub(rest, Wk.Out.names(TO, o)), u), K.p2.snd(St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), j), St.Sub(rest, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k))), q))}

def known.eta(kn: Bd.Known) -> {kn == Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _, _}:
      {==}

# what is made of the def k is the same, when what it comes from is
def made.local(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +kn: Bd.Known, +g: Nm.Trie<Nv.Sig>, +b: Nm.Trie<Bd.Iface>, +gd: Bool, +s: Nt.Side, +o: Wk.Out<TO>, +e: {Some{o} == Wk.Known.made(~lim, ~TO, ~mk, d, kn, s) : Maybe<&2, Wk.Out<TO>>}, h: K.Same(Nv.Sig, Co.Def.names(d), Bd.Known.sigs(kn), g),
  i: K.Same(Bd.Iface, Wk.Out.names(TO, o), Bd.Known.ifaces(kn), b), r: {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, k, b) : Maybe<&2, Bd.Iface>}, fq: {Bd.Known.found(kn) == gd : Bool}) ->
  {Wk.Known.made(~lim, ~TO, ~mk, d, kn, s) == Wk.Known.made(~lim, ~TO, ~mk, d, Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s) : Maybe<&2, Wk.Out<TO>>}:
  match d:
    case Some{+d0}:
      %Equal.sym(Bd.Known, kn, Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)}, known.eta(kn)) : {Some{Wk.Known.out(~lim, ~TO, ~mk, _, s, d0)} == Some{Wk.Known.out(~lim, ~TO, ~mk, Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0)} : Maybe<&2, Wk.Out<TO>>}
      Equal.cong(Wk.Out<TO>, Maybe<&2, Wk.Out<TO>>, x => Some{x}, Wk.Known.out(~lim, ~TO, ~mk, Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)}, s, d0), Wk.Known.out(~lim, ~TO, ~mk, Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0),
        Kn.out.same(~lim, ~TO, ~mk, s, Bd.Known.fuel(kn), d0, Bd.Known.sigs(kn), g, Bd.Known.ifaces(kn), b, Bd.Known.found(kn), gd, h, (%Na.made.names(~lim, ~TO, ~mk, d0, kn, s, o, Equal.sym(Maybe<&2, Wk.Out<TO>>, Some{o}, Wk.Known.made(~lim, ~TO, ~mk, Some{d0}, kn, s), e)) : K.Same(Bd.Iface, _, Bd.Known.ifaces(kn), b); i : K.Same(Bd.Iface, Na.Scoped(~lim, d0, kn), Bd.Known.ifaces(kn), b)), (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Nm.Trie.get(Bd.Iface, _, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, _, b) : Maybe<&2, Bd.Iface>}; r : {Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b) : Maybe<&2, Bd.Iface>}), fq))
    case None{}:
      {==}

def made.none(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, d: Maybe<&2, Bk.Def>, -kn: Bd.Known, -kj: Bd.Known, -s: Nt.Side, e: {d == None{} : Maybe<&2, Bk.Def>}) -> {Wk.Known.made(~lim, ~TO, ~mk, d, kn, s) == Wk.Known.made(~lim, ~TO, ~mk, d, kj, s) : Maybe<&2, Wk.Out<TO>>}:
  %Equal.sym(Maybe<&2, Bk.Def>, d, None{}, e) : {Wk.Known.made(~lim, ~TO, ~mk, _, kn, s) == Wk.Known.made(~lim, ~TO, ~mk, _, kj, s) : Maybe<&2, Wk.Out<TO>>}
  {==}

# a def that is neither done again nor dropped gives the same object as before
def made.stays(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +a: St.Out(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +c: St.Out(Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +o: Wk.Out<TO>, +eo: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}, +e: {Some{o} == Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k) : Maybe<&2, Wk.Out<TO>>}, +sub: St.Sub(Wk.Out.names(TO, o), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))) ->
  {Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k) == Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k) : Maybe<&2, Wk.Out<TO>>}:
  %Ag.def.stays(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), k), Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), x => Ag.again.def(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, x), a)) :
    {Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k) == Wk.Known.made(~lim, ~TO, ~mk, _, Co.Engine.known(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s) : Maybe<&2, Wk.Out<TO>>}
  Ag.fd.or.none(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, {Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k) == Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Co.Engine.known(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s) : Maybe<&2, Wk.Out<TO>>}, a, +fq =>
    made.local(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), k, Hi.named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k), Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Ifaces.trie(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Bd.Known.found(Co.Engine.known(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), s, o, e, sigs.agree(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), h, n, m, k, a, St.sub.refl(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))), ifs.agree(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Out.names(TO, o), h, n, m, k, s, o, eo, c, St.sub.refl(Wk.Out.names(TO, o)), sub), Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Co.Ifaces.trie(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))),
        If.redo.out(~lim, Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Fd(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Ag.Same(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.sigs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Diff.sigs(Ag.Found(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Ifaces{Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nil{}}, k, a)), fq), nz => made.none(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.known(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), s, nz))

def object.drop(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, c: Bool, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +a: St.Out(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), +e: {Co.Names.has(Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k) == c : Bool}, ih: Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, s)) ->
  Right(~TO, ~hom, Co.Entry.out(TO, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))))):
  match c:
    case True{}:
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Co.Entry.out(TO, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), s), None{}, En.drop.in(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, s, e)) :
        Right(~TO, ~hom, _, Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))))
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), En.drop.out(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, e)) :
        Right(~TO, ~hom, Co.Entry.out(TO, _, s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, _))
      right.move(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), {==}, ih, +o => +z => +x => +y => made.stays(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, m, k, s, a, e, o, z, x, y))

def object.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k) == b : Bool}, ih: Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, s)) -> Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, s):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), Co.Entry.bare(TO, Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))))),
        En.renew.in(TO, Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), k, e, Ag.again.once(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) :
        Right(~TO, ~hom, Co.Entry.out(TO, _, s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k)))
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Co.Entry.out(TO, Co.Entry.bare(TO, Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))))))), s), None{},
        En.bare.out(TO, Co.Picked.names(En.Renewed(TO, Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))))), s)) :
        Right(~TO, ~hom, _, Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k)))
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))), Hi.entry.stays(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, e)) :
        Right(~TO, ~hom, Co.Entry.out(TO, _, s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, k), Co.Entry.names(TO, _))
      object.drop(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Names.has(Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), h, n, m, k, s, e, {==}, ih)

# an entry with a new object o for the side r: this object, or an old one
def right.with(~TO: Data, ~hom: TO -> List<&2, Nt.Home>, r: Nt.Side, s: Nt.Side, e: Maybe<&2, Co.Entry<TO>>, -o: Wk.Out<TO>, -ks: List<&2, List<&2, Word(8n)>>, -m: Nt.Side -> Maybe<&2, Wk.Out<TO>>, p: Right(~TO, ~hom, Some{o}, m(r), ks), q: Right(~TO, ~hom, Co.Entry.out(TO, e, s), m(s), ks)) ->
  Right(~TO, ~hom, Co.Entry.out(TO, Some{Co.Entry.with(TO, Maybe.default(&2, Co.Entry<TO>, e, Co.Entry.empty(TO, Nil{})), r, o, ks)}, s), m(s), ks):
  match r s e:
    case Nt.Side.call{} Nt.Side.call{} None{}:
      p
    case Nt.Side.call{} Nt.Side.value{} None{}:
      q
    case Nt.Side.call{} Nt.Side.tree{} None{}:
      q
    case Nt.Side.value{} Nt.Side.call{} None{}:
      q
    case Nt.Side.value{} Nt.Side.value{} None{}:
      p
    case Nt.Side.value{} Nt.Side.tree{} None{}:
      q
    case Nt.Side.tree{} Nt.Side.call{} None{}:
      q
    case Nt.Side.tree{} Nt.Side.value{} None{}:
      q
    case Nt.Side.tree{} Nt.Side.tree{} None{}:
      p
    case Nt.Side.call{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      p
    case Nt.Side.call{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      q
    case Nt.Side.call{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      q
    case Nt.Side.value{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      q
    case Nt.Side.value{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      p
    case Nt.Side.value{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      q
    case Nt.Side.tree{} Nt.Side.call{} Some{Co.Entry{_, _, _, _}}:
      q
    case Nt.Side.tree{} Nt.Side.value{} Some{Co.Entry{_, _, _, _}}:
      q
    case Nt.Side.tree{} Nt.Side.tree{} Some{Co.Entry{_, _, _, _}}:
      p

# The names of an entry with a new object: those that the object uses
def sub.out(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, js: List<&2, List<&2, Word(8n)>>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +s: St.Sub(js, Wk.Out.names(TO, o))) -> St.Sub(js, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.out(~TR, ~TO, ~TL, ~hom, o, j, st, i, K.p2.fst(St.In(Wk.Out.names(TO, o), i), St.Sub(rest, Wk.Out.names(TO, o)), s)), sub.out(~TR, ~TO, ~TL, ~hom, rest, o, j, st, K.p2.snd(St.In(Wk.Out.names(TO, o), i), St.Sub(rest, Wk.Out.names(TO, o)), s))}

def homes.here(hs: List<&2, Nt.Home>, +r: Co.Picked, +g: St.Good(r)) -> Homed(hs, Co.Picked.names(Co.Homes.names(hs, r))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.homes.keep(rest, Co.Picked.add(k, r), k, St.add.here(k, r, g)), homes.here(rest, Co.Picked.add(k, r), St.add.good(k, r, g))}
    case Con{Nt.Home.rt{}, +rest}:
      homes.here(rest, r, g)

def Fit.is_all(f: Co.Fit) -> Bool:
  match f:
    case Co.Fit.all{}:
      True{}
    case _:
      False{}

def Fit.is_no(f: Co.Fit) -> Bool:
  match f:
    case Co.Fit.no{}:
      True{}
    case _:
      False{}

def picked.in(+r: Co.Picked, +g: St.Good(r), +k: List<&2, Word(8n)>, e: {Co.Picked.has(r, k) == True{} : Bool}) -> St.In(Co.Picked.names(r), k):
  Equal.trans(Bool, Co.Names.has(Co.Picked.names(r), k), Co.Picked.has(r, k), True{}, Equal.sym(Bool, Co.Picked.has(r, k), Co.Names.has(Co.Picked.names(r), k), St.picked.has(r, k, g)), e)

def own.step(b: Bool, c: Bool, +rest: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Co.Picked, h: {Fit.is_all(Co.Homes.fit(rest, k, r, Co.Fit.own{})) == False{} : Bool}) -> {Fit.is_all(Co.Fit.with(b, u => c, Co.Fit.own{}, f => Co.Homes.fit(rest, k, r, f))) == False{} : Bool}:
  match b c:
    case True{} _:
      h
    case False{} True{}:
      h
    case False{} False{}:
      {==}

# after the name of the def itself the names do not all fit
def own.not(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Co.Picked) -> {Fit.is_all(Co.Homes.fit(hs, k, r, Co.Fit.own{})) == False{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{_, +j}, +rest}:
      own.step(Co.Picked.has(r, j), Sd.Name.is_eq(j, k), rest, k, r, own.not(rest, k, r))
    case Con{Nt.Home.rt{}, +rest}:
      own.not(rest, k, r)

def all.step(b: Bool, c: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Co.Picked, +g: St.Good(r), eb: {Co.Picked.has(r, j) == b : Bool}, e: {Fit.is_all(Co.Fit.with(b, u => c, Co.Fit.all{}, f => Co.Homes.fit(rest, k, r, f))) == True{} : Bool},
  next: {Fit.is_all(Co.Homes.fit(rest, k, r, Co.Fit.all{})) == True{} : Bool} -> Homed(rest, Co.Picked.names(r))) -> K.P2(St.In(Co.Picked.names(r), j), Homed(rest, Co.Picked.names(r))):
  match b c:
    case True{} _:
      Tuple{picked.in(r, g, j, eb), next(e)}
    case False{} True{}:
      K.ft(K.P2(St.In(Co.Picked.names(r), j), Homed(rest, Co.Picked.names(r))), Equal.trans(Bool, True{}, Fit.is_all(Co.Homes.fit(rest, k, r, Co.Fit.own{})), False{}, Equal.sym(Bool, Fit.is_all(Co.Homes.fit(rest, k, r, Co.Fit.own{})), True{}, e), own.not(rest, k, r)))
    case False{} False{}:
      K.ff(K.P2(St.In(Co.Picked.names(r), j), Homed(rest, Co.Picked.names(r))), e)

# they all fit, so each home has one of the names
def homes.all(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Co.Picked, +g: St.Good(r), +e: {Fit.is_all(Co.Homes.fit(hs, k, r, Co.Fit.all{})) == True{} : Bool}) -> Homed(hs, Co.Picked.names(r)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      all.step(Co.Picked.has(r, j), Sd.Name.is_eq(j, k), j, rest, k, r, g, {==}, e, x => homes.all(rest, k, r, g, x))
    case Con{Nt.Home.rt{}, +rest}:
      homes.all(rest, k, r, g, e)

def mine.step(b: Bool, c: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Co.Picked, +g: St.Good(r), +f: Co.Fit, eb: {Co.Picked.has(r, j) == b : Bool}, ec: {Sd.Name.is_eq(j, k) == c : Bool}, e: {Fit.is_no(Co.Fit.with(b, u => c, f, x => Co.Homes.fit(rest, k, r, x))) == False{} : Bool},
  next: @+x: Co.Fit -> {Fit.is_no(Co.Homes.fit(rest, k, r, x)) == False{} : Bool} -> Homed(rest, Co.Picked.names(Co.Picked.add(k, r)))) -> K.P2(St.In(Co.Picked.names(Co.Picked.add(k, r)), j), Homed(rest, Co.Picked.names(Co.Picked.add(k, r)))):
  match b c:
    case True{} _:
      Tuple{St.add.keep(k, r, j, picked.in(r, g, j, eb)), next(f, e)}
    case False{} True{}:
      Tuple{(%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, ec)) : St.In(Co.Picked.names(Co.Picked.add(k, r)), _); St.add.here(k, r, g)), next(Co.Fit.own{}, e)}
    case False{} False{}:
      K.ft(K.P2(St.In(Co.Picked.names(Co.Picked.add(k, r)), j), Homed(rest, Co.Picked.names(Co.Picked.add(k, r)))), e)

# with the name of the def itself they do
def homes.mine(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Co.Picked, +g: St.Good(r), +f: Co.Fit, +e: {Fit.is_no(Co.Homes.fit(hs, k, r, f)) == False{} : Bool}) -> Homed(hs, Co.Picked.names(Co.Picked.add(k, r))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      mine.step(Co.Picked.has(r, j), Sd.Name.is_eq(j, k), j, rest, k, r, g, f, {==}, {==}, e, +x => y => homes.mine(rest, k, r, g, x, y))
    case Con{Nt.Home.rt{}, +rest}:
      homes.mine(rest, k, r, g, f, e)

def homes.new(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, f: Co.Fit, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, e: {Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st) == f : Co.Fit}) -> Homed(Hi.Homes(~TO, ~hom, o), Co.Picked.names(Hi.New.if(~TR, ~TO, ~TL, ~hom, f, o, j, st))):
  match f:
    case Co.Fit.all{}:
      homes.all(Hi.Homes(~TO, ~hom, o), j, Hi.From(TR, TO, TL, o, j, st), Hi.from.good(TR, TO, TL, o, j, st), Equal.cong(Co.Fit, Bool, x => Fit.is_all(x), Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st), Co.Fit.all{}, e))
    case Co.Fit.own{}:
      homes.mine(Hi.Homes(~TO, ~hom, o), j, Hi.From(TR, TO, TL, o, j, st), Hi.from.good(TR, TO, TL, o, j, st), Co.Fit.all{}, Equal.cong(Co.Fit, Bool, x => Fit.is_no(x), Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st), Co.Fit.own{}, e))
    case Co.Fit.no{}:
      homes.here(Hi.Homes(~TO, ~hom, o), Hi.From(TR, TO, TL, o, j, st), Hi.from.good(TR, TO, TL, o, j, st))

def new.uses(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>) -> Uses(~TO, ~hom, o, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st))):
  Tuple{sub.out(~TR, ~TO, ~TL, ~hom, Wk.Out.names(TO, o), o, j, st, St.sub.refl(Wk.Out.names(TO, o))), homes.new(~TR, ~TO, ~TL, ~hom, Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, j, st, {==})}

# and those that an object uses that is there already
def sub.used(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, js: List<&2, List<&2, Word(8n)>>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +s: St.Sub(js, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)))) -> St.Sub(js, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.used(~TR, ~TO, ~TL, ~hom, o, j, st, i, K.p2.fst(St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), i), St.Sub(rest, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), s)),
        sub.used(~TR, ~TO, ~TL, ~hom, rest, o, j, st, K.p2.snd(St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), i), St.Sub(rest, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), s))}

def homed.used(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, hs: List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +s: Homed(hs, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)))) -> Homed(hs, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.new.used(~TR, ~TO, ~TL, ~hom, o, j, st, k, K.p2.fst(St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), k), Homed(rest, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), s)),
        homed.used(~TR, ~TO, ~TL, ~hom, rest, o, j, st, K.p2.snd(St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), k), Homed(rest, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), s))}
    case Con{Nt.Home.rt{}, +rest}:
      homed.used(~TR, ~TO, ~TL, ~hom, rest, o, j, st, s)

def none.some(-O: Data, -o: Wk.Out<O>, e: {None{} == Some{o} : Maybe<&2, Wk.Out<O>>}) -> Empty:
  (%e : (m => Bool.pick(Type, Maybe.is_some(&2, Wk.Out<O>, m), Empty, Unit))(_); Unit{} : Empty)

def used.no(-O: Data, -G: Type, -a: Wk.Out<O>, e: {None{} == Some{a} : Maybe<&2, Wk.Out<O>>}) -> G:
  Empty.absurd(G, none.some(O, a, e))

# an entry with an object keeps its names
def used.names(-O: Data, e: Maybe<&2, Co.Entry<O>>, s: Nt.Side, -a: Wk.Out<O>, f: {Co.Entry.out(O, e, s) == Some{a} : Maybe<&2, Wk.Out<O>>}) -> {Co.Entry.names(O, e) == Co.Entry.used(O, e) : List<&2, List<&2, Word(8n)>>}:
  match e s:
    case None{} Nt.Side.call{}:
      {==}
    case None{} Nt.Side.value{}:
      {==}
    case None{} Nt.Side.tree{}:
      {==}
    case Some{Co.Entry{+ks, None{}, None{}, None{}}} Nt.Side.call{}:
      used.no(O, {ks == Nil{} : List<&2, List<&2, Word(8n)>>}, a, f)
    case Some{Co.Entry{+ks, None{}, None{}, None{}}} Nt.Side.value{}:
      used.no(O, {ks == Nil{} : List<&2, List<&2, Word(8n)>>}, a, f)
    case Some{Co.Entry{+ks, None{}, None{}, None{}}} Nt.Side.tree{}:
      used.no(O, {ks == Nil{} : List<&2, List<&2, Word(8n)>>}, a, f)
    case Some{Co.Entry{_, Some{_}, _, _}} _:
      {==}
    case Some{Co.Entry{_, None{}, Some{_}, _}} _:
      {==}
    case Some{Co.Entry{_, None{}, None{}, Some{_}}} _:
      {==}

# what is right with the old names is right with those of the entry with o
def right.names(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, x: Maybe<&2, Wk.Out<TO>>, -m: Maybe<&2, Wk.Out<TO>>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +s: Nt.Side, +ex: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, j), s) == x : Maybe<&2, Wk.Out<TO>>}, t: Right(~TO, ~hom, x, m, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, j)))) -> Right(~TO, ~hom, x, m, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st))):
  match x:
    case None{}:
      Unit{}
    case Some{+a}:
      (e, +u) = t
      +v = {(%used.names(TO, Ag.Entry.at(TR, TO, TL, st, j), s, a, ex) : Uses(~TO, ~hom, a, _); u) : Uses(~TO, ~hom, a, Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)))}
      Tuple{e, Tuple{sub.used(~TR, ~TO, ~TL, ~hom, Wk.Out.names(TO, a), o, j, st, K.p2.fst(St.Sub(Wk.Out.names(TO, a), Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), Homed(hom(Wk.Out.obj(TO, a)), Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), v)),
        homed.used(~TR, ~TO, ~TL, ~hom, hom(Wk.Out.obj(TO, a)), o, j, st, K.p2.snd(St.Sub(Wk.Out.names(TO, a), Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), Homed(hom(Wk.Out.obj(TO, a)), Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), v))}}

# what the engine would make is the same
def made.kept(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +s: Nt.Side) -> {Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), s, k) == Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k) : Maybe<&2, Wk.Out<TO>>}:
  Hi.keep.rest(~TR, ~TO, ~TL, ~hom, rt => ds => kn => ws => {Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, ds), kn, s) == Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k) : Maybe<&2, Wk.Out<TO>>}, o, r, j, st, {==})

def object.keep(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, b: Bool, +o: Wk.Out<TO>, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +f: {Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, r, j) == Some{o} : Maybe<&2, Wk.Out<TO>>}, ih: Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, k, s)) -> Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), k, s):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), _, s)
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), s, j), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, j), made.kept(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, o, r, j, st, j, s)) : Right(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), j), s), _, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), j)))
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), j)), Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), Hi.kept.names(~TR, ~TO, ~TL, ~hom, o, r, j, st)) : Right(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), j), s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, j), _)
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), j), Some{Hi.Kept(~TR, ~TO, ~TL, ~hom, o, r, j, st)}, Hi.kept.here(~TR, ~TO, ~TL, ~hom, o, r, j, st)) : Right(~TO, ~hom, Co.Entry.out(TO, _, s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, j), Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)))
      right.with(~TO, ~hom, r, s, Ag.Entry.at(TR, TO, TL, st, j), o, Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), x => Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, x, j), Tuple{Equal.sym(Maybe<&2, Wk.Out<TO>>, Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, r, j), Some{o}, f), new.uses(~TR, ~TO, ~TL, ~hom, o, j, st)}, right.names(~TR, ~TO, ~TL, ~hom, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, st, j), s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, j), o, j, st, s, {==}, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, _, s); ih : Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, j, s))))
    case False{}:
      %Equal.sym(Maybe<&2, Wk.Out<TO>>, Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), s, k), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k), made.kept(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, o, r, j, st, k, s)) : Right(~TO, ~hom, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), k), s), _, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), k)))
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, r, j, st), k), Ag.Entry.at(TR, TO, TL, st, k), Hi.kept.other(~TR, ~TO, ~TL, ~hom, o, r, j, st, k, e)) : Right(~TO, ~hom, Co.Entry.out(TO, _, s), Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, k), Co.Entry.names(TO, _))
      ih

# FACT: each object is the one that a fresh compile of these defs would make
def objects.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +s: Nt.Side) -> Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k, s):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      object.move(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), rest, n, m, k, s, {==}, objects.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, s))
    case Con{Op.Op.made{+r, +j}, +rest}:
      +ih = objects.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, s)
      Hi.made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st => Object.right(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st, k, s), r, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih, +o => f => e => object.keep(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Sd.Name.is_eq(j, k), o, r, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, s, {==}, f, ih))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => Right(~TO, ~hom, Co.Entry.out(TO, Nm.Trie.get(Co.Entry<TO>, k, es), s), Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, ds), kn, s), Co.Entry.names(TO, Nm.Trie.get(Co.Entry<TO>, k, es))), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, objects.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, s))
