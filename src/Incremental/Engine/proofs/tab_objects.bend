# The engine: its interfaces and objects are those of its defs
# =============================================================

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/Wasm/Build/proofs/known.bend as Kn
import ../impl.bend as Eg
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
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/Wasm/Link/impl.bend as Lk2

# Signatures of the names in a term
# ---------------------------------

# names that the set of other signatures misses have the same signatures
def local.sigs(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +u: {Co.Picked.misses(xs, Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))) == True{} : Bool}) -> K.Same(Nv.Sig, xs, Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +o = Kt.not.t(Co.Picked.has(Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), j), Kt.and.l(Bool.not(Co.Picked.has(Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), j)), Co.Picked.misses(rest, Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))), u))
      Tuple{Ag.sig.stays(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), j,
          (%St.picked.has(Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), j, K.p2.snd(St.Good(Co.Diff.defs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))), St.Good(Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))), Ag.found.goods(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))) : {_ == False{} : Bool}; o : St.Out(Df.Ss(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), j)),
          Hi.sigs.ok(h, n, j)),
        local.sigs(rest, h, n, m, K.and.r(Bool.not(Co.Picked.has(Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), j)), Co.Picked.misses(rest, Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))), u))}

# the names xs in the term of k have the same signatures, when k is not done again
def sigs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +o: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k), +s: St.Sub(xs, Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)))) ->
  K.Same(Nv.Sig, xs, Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +p = {K.p2.fst(St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)), j), St.Sub(rest, Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k))), s) : St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)), j)}
      +r = Hi.users.ok(h, n, k, j, Na.term.ok(h, n, k, j, p))
      Tuple{Ag.sig.stays(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), j, Ag.not.in(Co.Names.has(Df.Ss(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), j), Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k), x => Ag.again.sig(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), j, k, x, p, r), o), Hi.sigs.ok(h, n, j)),
        sigs.agree(rest, h, n, m, k, o, K.p2.snd(St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)), j), St.Sub(rest, Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k))), s))}

# Interfaces
# ----------

def iface.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +fd: Bool, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Co.Def.names(d), f, g), p: {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}) ->
  {Co.Iface.of(~Tune.limits(), d, fd, f, t) == Co.Iface.of(~Tune.limits(), d, fd, g, u) : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      Equal.cong(Bd.Iface, Maybe<&2, Bd.Iface>, x => Some{x}, Bd.Def.iface(~Tune.limits(), fd, f, t, d0), Bd.Def.iface(~Tune.limits(), fd, g, u, d0),
        Kn.iface.same(fd, d0, f, g, t, u, h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Pm.Prims.at(t, _) == Pm.Prims.at(u, _) : Maybe<&2, Pm.Prim>}; p : {Pm.Prims.at(t, Bd.Def.name(d0)) == Pm.Prims.at(u, Bd.Def.name(d0)) : Maybe<&2, Pm.Prim>})))
    case None{}:
      {==}

# whether the Iface of k is the one of its def
def Iface.right(st: Eg.Engine, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, s)) == Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, s, j), Bd.Known.found(Eg.Engine.known(s)), Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, s), Eg.Engine.defs(s)) : Maybe<&2, Bd.Iface>}

def ifs.move(b: Bool, +h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k) == b : Bool}, +ih: Iface.right(Op.run(h, n), k)) -> Iface.right(Mv.Move.run(m, Op.run(h, n)), k):
  match b:
    case True{}:
      If.redo.in(~Tune.limits(), Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Co.Ifaces{Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Nil{}}, k,
        e, Ag.again.once(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), ih, u => local.sigs(Co.Def.names(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))), h, n, m, u))
    case False{}:
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n))),
        If.redo.out(~Tune.limits(), Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Same(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), Co.Ifaces{Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Nil{}}, k, e)) :
        {_ == Co.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))) : Maybe<&2, Bd.Iface>}
      %Ag.def.stays(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), k, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), k), Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k), x => Ag.again.def(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), k, x), e)) :
        {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n))) == Co.Iface.of(~Tune.limits(), _, Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))) : Maybe<&2, Bd.Iface>}
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), ih,
       Equal.trans(Maybe<&2, Bd.Iface>, Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), Ag.fd.stays(m, Op.run(h, n), k, Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), e),
        iface.local(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), k, Hi.named.ok(h, n, k), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Sigs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)),
          sigs.agree(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)), h, n, m, k, e, St.sub.refl(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)))),
          Pr.at.same(Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k, Na.looked.stay(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Prims.names(Eg.Engine.defs(Op.run(h, n)), k), m, Op.run(h, n), k, e, St.sub.refl(Eg.Prims.names(Eg.Engine.defs(Op.run(h, n)), k)), Na.looks.ok(h, n, k))))))

# FACT: each Iface is the one of its def
def ifs.ok(h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>) -> Iface.right(Op.run(h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      ifs.move(Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(rest, n)), k), rest, n, m, k, {==}, ifs.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = ifs.ok(rest, n, k)
      Hi.made.rest(rt => ds => kn => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Co.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, ds), Bd.Known.found(kn), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(Ob.Obj, Ob.Obj, Lk2.Linked, rt => ds => kn => es => us => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Co.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, ds), Bd.Known.found(kn), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, Op.run(rest, n), pl, la, ifs.ok(rest, n, k))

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
def Uses(+o: Wk.Out<Ob.Obj>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(St.Sub(Wk.Out.names(Ob.Obj, o), ks), Homed(Ob.Obj.homes(Wk.Out.obj(Ob.Obj, o), Nil{}), ks))

# whether the object x is what m says, and uses only the names ks
def Right(x: Maybe<&2, Wk.Out<Ob.Obj>>, -m: Maybe<&2, Wk.Out<Ob.Obj>>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match x:
    case Some{+o}:
      K.P2({Some{o} == m : Maybe<&2, Wk.Out<Ob.Obj>>}, Uses(o, ks))
    case None{}:
      Unit

def Object.right(st: Eg.Engine, k: List<&2, Word(8n)>, s: Nt.Side) -> Data:
  +t = st
  +j = k
  +r = s
  Right(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, t, j), r), Hi.Made(t, r, j), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, t, j)))

def right.move(x: Maybe<&2, Wk.Out<Ob.Obj>>, -y: Maybe<&2, Wk.Out<Ob.Obj>>, +m: Maybe<&2, Wk.Out<Ob.Obj>>, +w: Maybe<&2, Wk.Out<Ob.Obj>>, +ks: List<&2, List<&2, Word(8n)>>, ex: {y == x : Maybe<&2, Wk.Out<Ob.Obj>>}, r: Right(x, m, ks),
  f: @+o: Wk.Out<Ob.Obj> -> {y == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>} -> {Some{o} == m : Maybe<&2, Wk.Out<Ob.Obj>>} -> St.Sub(Wk.Out.names(Ob.Obj, o), ks) -> {m == w : Maybe<&2, Wk.Out<Ob.Obj>>}) -> Right(x, w, ks):
  match x:
    case Some{+o}:
      (+e, +u) = r
      Tuple{Equal.trans(Maybe<&2, Wk.Out<Ob.Obj>>, Some{o}, m, w, e, f(o, ex, e, K.p2.fst(St.Sub(Wk.Out.names(Ob.Obj, o), ks), Homed(Ob.Obj.homes(Wk.Out.obj(Ob.Obj, o), Nil{}), ks), u))), u}
    case None{}:
      Unit{}

# a name i that the object o of the def k comes from has the same Iface, when the object is not
# dropped. wide: whether the engine looks at the object itself; uses: whether k uses a name
# with another Iface
def stays.if(-R: Data, -O: Data, -L: Data, uses: Bool, +st: Co.Engine<R, O, L>, +ks: List<&2, List<&2, Word(8n)>>, +cs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Wk.Out<O>, +i: List<&2, Word(8n)>, +eo: {Co.Entry.out(O, Ag.Entry.at(R, O, L, st, k), s) == Some{o} : Maybe<&2, Wk.Out<O>>}, +n: St.In(Wk.Out.names(O, o), i),
  eu: {Co.Names.has(ks, k) == uses : Bool}, +c: St.Out(Co.Names.hit(O, ks, Co.Picked.of(cs), Co.Engine.entries(R, O, L, st)), k), f: St.In(cs, i) -> St.In(ks, k)) -> St.Out(cs, i):
  match uses:
    case True{}:
      Ag.not.in(Co.Names.has(cs, i), Co.Names.has(Co.Names.hit(O, ks, Co.Picked.of(cs), Co.Engine.entries(R, O, L, st)), k),
        x => Pk.hit.here(O, ks, Co.Picked.of(cs), Co.Engine.entries(R, O, L, st), k, eu, Pk.entry.hit(O, Ag.Entry.at(R, O, L, st, k), s, o, Co.Picked.of(cs), i, eo, n, Ag.picked.in(Co.Picked.of(cs), i, St.of.good(cs), St.of.here(cs, i, x)))), c)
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
def ifs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Wk.Out<Ob.Obj>, +eo: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}, +c: St.Out(Ag.Dropped(m, Op.run(h, n)), k),
  +u: St.Sub(xs, Wk.Out.names(Ob.Obj, o)), +q: St.Sub(xs, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)))) ->
  K.Same(Bd.Iface, xs, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Co.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +st = Op.run(h, n)
      +r = Hi.users.ok(h, n, k, j, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), j), St.Sub(rest, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k))), q))
      Tuple{Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Co.Ifaces.trie(Ag.Redone(m, st))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, st)),
          If.redo.changed(~Tune.limits(), Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Eg.Engine.defs(st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Ag.Same(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, st)), Co.Ifaces{Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, st), Nil{}}, j,
            iface.stays(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.is_wide(st), st, Ag.Marked(m, st), Co.Ifaces.changed(Ag.Redone(m, st)), k, s, o, j, eo, K.p2.fst(St.In(Wk.Out.names(Ob.Obj, o), j), St.Sub(rest, Wk.Out.names(Ob.Obj, o)), u), c,
              x => Us.all.here(Co.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(st), Co.Picked.empty(), j, k, St.good.empty(), x, r)))),
        ifs.agree(rest, h, n, m, k, s, o, eo, c, K.p2.snd(St.In(Wk.Out.names(Ob.Obj, o), j), St.Sub(rest, Wk.Out.names(Ob.Obj, o)), u), K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), j), St.Sub(rest, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k))), q))}

def known.eta(kn: Bd.Known) -> {kn == Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _, _}:
      {==}

# what is made of the def k is the same, when what it comes from is
def made.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +kn: Bd.Known, +g: Nm.Trie<Nv.Sig>, +b: Nm.Trie<Bd.Iface>, +gd: Bool, +s: Nt.Side, +o: Wk.Out<Ob.Obj>, +e: {Some{o} == Bui.Known.made(d, kn, s) : Maybe<&2, Wk.Out<Ob.Obj>>}, h: K.Same(Nv.Sig, Co.Def.names(d), Bd.Known.sigs(kn), g),
  i: K.Same(Bd.Iface, Wk.Out.names(Ob.Obj, o), Bd.Known.ifaces(kn), b), r: {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, k, b) : Maybe<&2, Bd.Iface>}, fq: {Bd.Known.found(kn) == gd : Bool}) ->
  {Bui.Known.made(d, kn, s) == Bui.Known.made(d, Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match d:
    case Some{+d0}:
      %Equal.sym(Bd.Known, kn, Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)}, known.eta(kn)) : {Some{Bui.Known.out(_, s, d0)} == Some{Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0)} : Maybe<&2, Wk.Out<Ob.Obj>>}
      Equal.cong(Wk.Out<Ob.Obj>, Maybe<&2, Wk.Out<Ob.Obj>>, x => Some{x}, Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)}, s, d0), Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0),
        Kn.out.same(s, Bd.Known.fuel(kn), d0, Bd.Known.sigs(kn), g, Bd.Known.ifaces(kn), b, Bd.Known.found(kn), gd, h,
          (%Na.made.names(d0, kn, s, o, Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Some{o}, Bui.Known.made(Some{d0}, kn, s), e)) : K.Same(Bd.Iface, _, Bd.Known.ifaces(kn), b); i : K.Same(Bd.Iface, Na.Scoped(d0, kn), Bd.Known.ifaces(kn), b)),
          (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Nm.Trie.get(Bd.Iface, _, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, _, b) : Maybe<&2, Bd.Iface>}; r : {Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b) : Maybe<&2, Bd.Iface>}), fq))
    case None{}:
      {==}

def made.none(d: Maybe<&2, Bk.Def>, -kn: Bd.Known, -kj: Bd.Known, -s: Nt.Side, e: {d == None{} : Maybe<&2, Bk.Def>}) -> {Bui.Known.made(d, kn, s) == Bui.Known.made(d, kj, s) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  %Equal.sym(Maybe<&2, Bk.Def>, d, None{}, e) : {Bui.Known.made(_, kn, s) == Bui.Known.made(_, kj, s) : Maybe<&2, Wk.Out<Ob.Obj>>}
  {==}

# a def that is neither done again nor dropped gives the same object as before
def made.stays(+h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +a: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k), +c: St.Out(Ag.Dropped(m, Op.run(h, n)), k), +o: Wk.Out<Ob.Obj>, +eo: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}, +e: {Some{o} == Hi.Made(Op.run(h, n), s, k) : Maybe<&2, Wk.Out<Ob.Obj>>}, +sub: St.Sub(Wk.Out.names(Ob.Obj, o), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)))) ->
  {Hi.Made(Op.run(h, n), s, k) == Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  %Ag.def.stays(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), k, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), k), Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k), x => Ag.again.def(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), k, x), a)) :
    {Hi.Made(Op.run(h, n), s, k) == Bui.Known.made(_, Eg.Engine.known(Mv.Move.run(m, Op.run(h, n))), s) : Maybe<&2, Wk.Out<Ob.Obj>>}
  Ag.fd.or.none(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n), k, {Hi.Made(Op.run(h, n), s, k) == Bui.Known.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Eg.Engine.known(Mv.Move.run(m, Op.run(h, n))), s) : Maybe<&2, Wk.Out<Ob.Obj>>}, a,
    +fq =>
    made.local(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), k, Hi.named.ok(h, n, k), Eg.Engine.known(Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Co.Ifaces.trie(Ag.Redone(m, Op.run(h, n))), Bd.Known.found(Eg.Engine.known(Mv.Move.run(m, Op.run(h, n)))), s, o, e,
      sigs.agree(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)), h, n, m, k, a, St.sub.refl(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)))),
      ifs.agree(Wk.Out.names(Ob.Obj, o), h, n, m, k, s, o, eo, c, St.sub.refl(Wk.Out.names(Ob.Obj, o)), sub),
      Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Co.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n))),
        If.redo.out(~Tune.limits(), Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Fd(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Ag.Same(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.sigs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Co.Diff.sigs(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n))), Co.Ifaces{Ag.Ifs(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n)), Nil{}}, k, a)), fq),
    nz => made.none(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), Eg.Engine.known(Op.run(h, n)), Eg.Engine.known(Mv.Move.run(m, Op.run(h, n))), s, nz))

def object.drop(c: Bool, +h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +a: St.Out(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k), +e: {Co.Names.has(Ag.Dropped(m, Op.run(h, n)), k) == c : Bool}, ih: Object.right(Op.run(h, n), k, s)) ->
  Right(Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))))):
  match c:
    case True{}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), s), None{}, En.drop.in(Ob.Obj, Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)), k, s, e)) :
        Right(_, Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))))))
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), En.drop.out(Ob.Obj, Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)), k, e)) :
        Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(_))
      right.move(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), s), Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k), s), Hi.Made(Op.run(h, n), s, k), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(h, n), k)), {==}, ih, +o => +z => +x => +y => made.stays(h, n, m, k, s, a, e, o, z, x, y))

def object.move(b: Bool, +h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k) == b : Bool}, ih: Object.right(Op.run(h, n), k, s)) -> Object.right(Mv.Move.run(m, Op.run(h, n)), k, s):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(m, Op.run(h, n)), k), Eg.Entry.bare(Co.Picked.names(En.Renewed(Ob.Obj, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))))))),
        En.renew.in(Ob.Obj, Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))), k, e, Ag.again.once(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)))) :
        Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(m, Op.run(h, n)), k)))
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Eg.Entry.out(Eg.Entry.bare(Co.Picked.names(En.Renewed(Ob.Obj, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))))))), s), None{},
        En.bare.out(Ob.Obj, Co.Picked.names(En.Renewed(Ob.Obj, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(h, n)), k, Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))))), s)) :
        Right(_, Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(m, Op.run(h, n)), k)))
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(m, Op.run(h, n)), k), Nm.Trie.get(Co.Entry<Ob.Obj>, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), Hi.entry.stays(m, Op.run(h, n), k, e)) :
        Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(_))
      object.drop(Co.Names.has(Ag.Dropped(m, Op.run(h, n)), k), h, n, m, k, s, e, {==}, ih)

# an entry with a new object o for the side r: this object, or an old one
def right.with(r: Nt.Side, s: Nt.Side, e: Maybe<&2, Co.Entry<Ob.Obj>>, -o: Wk.Out<Ob.Obj>, -ks: List<&2, List<&2, Word(8n)>>, -m: Nt.Side -> Maybe<&2, Wk.Out<Ob.Obj>>, p: Right(Some{o}, m(r), ks), q: Right(Eg.Entry.out(e, s), m(s), ks)) ->
  Right(Eg.Entry.out(Some{Co.Entry.with(Ob.Obj, Maybe.default(&2, Co.Entry<Ob.Obj>, e, Co.Entry.empty(Ob.Obj, Nil{})), r, o, ks)}, s), m(s), ks):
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
def sub.out(js: List<&2, List<&2, Word(8n)>>, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Wk.Out.names(Ob.Obj, o))) -> St.Sub(js, Co.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.out(o, j, st, i, K.p2.fst(St.In(Wk.Out.names(Ob.Obj, o), i), St.Sub(rest, Wk.Out.names(Ob.Obj, o)), s)), sub.out(rest, o, j, st, K.p2.snd(St.In(Wk.Out.names(Ob.Obj, o), i), St.Sub(rest, Wk.Out.names(Ob.Obj, o)), s))}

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

def homes.new(f: Co.Fit, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, e: {Hi.Fits(o, j, st) == f : Co.Fit}) -> Homed(Hi.Homes(o), Co.Picked.names(Hi.New.if(f, o, j, st))):
  match f:
    case Co.Fit.all{}:
      homes.all(Hi.Homes(o), j, Hi.From(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), Hi.from.good(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), Equal.cong(Co.Fit, Bool, x => Fit.is_all(x), Hi.Fits(o, j, st), Co.Fit.all{}, e))
    case Co.Fit.own{}:
      homes.mine(Hi.Homes(o), j, Hi.From(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), Hi.from.good(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), Co.Fit.all{}, Equal.cong(Co.Fit, Bool, x => Fit.is_no(x), Hi.Fits(o, j, st), Co.Fit.own{}, e))
    case Co.Fit.no{}:
      homes.here(Hi.Homes(o), Hi.From(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), Hi.from.good(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st))

def new.uses(+o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Uses(o, Co.Picked.names(Hi.New(o, j, st))):
  Tuple{sub.out(Wk.Out.names(Ob.Obj, o), o, j, st, St.sub.refl(Wk.Out.names(Ob.Obj, o))), homes.new(Hi.Fits(o, j, st), o, j, st, {==})}

# and those that an object uses that is there already
def sub.used(js: List<&2, List<&2, Word(8n)>>, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)))) -> St.Sub(js, Co.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.used(o, j, st, i, K.p2.fst(St.In(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), i), St.Sub(rest, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), s)),
        sub.used(rest, o, j, st, K.p2.snd(St.In(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), i), St.Sub(rest, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), s))}

def homed.used(hs: List<&2, Nt.Home>, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: Homed(hs, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)))) -> Homed(hs, Co.Picked.names(Hi.New(o, j, st))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.new.used(o, j, st, k, K.p2.fst(St.In(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), k), Homed(rest, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), s)),
        homed.used(rest, o, j, st, K.p2.snd(St.In(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), k), Homed(rest, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), s))}
    case Con{Nt.Home.rt{}, +rest}:
      homed.used(rest, o, j, st, s)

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
def right.names(x: Maybe<&2, Wk.Out<Ob.Obj>>, -m: Maybe<&2, Wk.Out<Ob.Obj>>, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: Nt.Side, +ex: {Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j), s) == x : Maybe<&2, Wk.Out<Ob.Obj>>}, t: Right(x, m, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)))) -> Right(x, m, Co.Picked.names(Hi.New(o, j, st))):
  match x:
    case None{}:
      Unit{}
    case Some{+a}:
      (e, +u) = t
      +v = {(%used.names(Ob.Obj, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j), s, a, ex) : Uses(a, _); u) : Uses(a, Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)))}
      Tuple{e, Tuple{sub.used(Wk.Out.names(Ob.Obj, a), o, j, st, K.p2.fst(St.Sub(Wk.Out.names(Ob.Obj, a), Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), Homed(Ob.Obj.homes(Wk.Out.obj(Ob.Obj, a), Nil{}), Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), v)),
        homed.used(Ob.Obj.homes(Wk.Out.obj(Ob.Obj, a), Nil{}), o, j, st, K.p2.snd(St.Sub(Wk.Out.names(Ob.Obj, a), Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), Homed(Ob.Obj.homes(Wk.Out.obj(Ob.Obj, a), Nil{}), Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), v))}}

# what the engine would make is the same
def made.kept(+o: Wk.Out<Ob.Obj>, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +s: Nt.Side) -> {Hi.Made(Eg.Engine.keep(o, r, j, st), s, k) == Hi.Made(st, s, k) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  Hi.keep.rest(rt => ds => kn => ws => {Bui.Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s) == Hi.Made(st, s, k) : Maybe<&2, Wk.Out<Ob.Obj>>}, o, r, j, st, {==})

def object.keep(b: Bool, +o: Wk.Out<Ob.Obj>, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +f: {Hi.Made(st, r, j) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}, ih: Object.right(st, k, s)) -> Object.right(Eg.Engine.keep(o, r, j, st), k, s):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Object.right(Eg.Engine.keep(o, r, j, st), _, s)
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Hi.Made(Eg.Engine.keep(o, r, j, st), s, j), Hi.Made(st, s, j), made.kept(o, r, j, st, j, s)) : Right(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), j), s), _, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), j)))
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), j)), Co.Picked.names(Hi.New(o, j, st)), Hi.kept.names(o, r, j, st)) : Right(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), j), s), Hi.Made(st, s, j), _)
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), j), Some{Hi.Kept(o, r, j, st)}, Hi.kept.here(o, r, j, st)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, j), Co.Picked.names(Hi.New(o, j, st)))
      right.with(r, s, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j), o, Co.Picked.names(Hi.New(o, j, st)), x => Hi.Made(st, x, j),
        Tuple{Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Hi.Made(st, r, j), Some{o}, f), new.uses(o, j, st)},
        right.names(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j), s), Hi.Made(st, s, j), o, j, st, s, {==}, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : Object.right(st, _, s); ih : Object.right(st, j, s))))
    case False{}:
      %Equal.sym(Maybe<&2, Wk.Out<Ob.Obj>>, Hi.Made(Eg.Engine.keep(o, r, j, st), s, k), Hi.Made(st, s, k), made.kept(o, r, j, st, k, s)) : Right(Eg.Entry.out(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), k), s), _, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), k)))
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, r, j, st), k), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k), Hi.kept.other(o, r, j, st, k, e)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, k), Eg.Entry.names(_))
      ih

# FACT: each object is the one that a fresh compile of these defs would make
def objects.ok(h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>, +s: Nt.Side) -> Object.right(Op.run(h, n), k, s):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      object.move(Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(rest, n)), k), rest, n, m, k, s, {==}, objects.ok(rest, n, k, s))
    case Con{Op.Op.made{+r, +j}, +rest}:
      +ih = objects.ok(rest, n, k, s)
      Hi.made.case(st => Object.right(st, k, s), r, j, Op.run(rest, n), ih, +o => f => e => object.keep(Sd.Name.is_eq(j, k), o, r, j, Op.run(rest, n), k, s, {==}, f, ih))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(Ob.Obj, Ob.Obj, Lk2.Linked, rt => ds => kn => es => us => ws => Right(Eg.Entry.out(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es), s), Bui.Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es))), Op.run(rest, n), pl, la, objects.ok(rest, n, k, s))
