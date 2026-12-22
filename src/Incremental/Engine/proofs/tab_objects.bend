# The engine: its interfaces and objects are those of its defs
# =============================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Build/proofs/known.bend as Kn
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./entries.bend as En
import ./diff.bend as Df
import ./prims.bend as Pr
import ./ifaces.bend as If
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_names.bend as Na

# Signatures of the names in a term
# ---------------------------------

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# names that the set of other signatures misses have the same signatures
def local.sigs(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +u: {Eg.Picked.misses(xs, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))) == True{} : Bool}) -> K.Same(Nv.Sig, xs, Ag.Sigs(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +o = not.true(Eg.Picked.has(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), j), K.and.l(Bool.not(Eg.Picked.has(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), j)), Eg.Picked.misses(rest, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))), u))
      Tuple{Ag.sig.stays(m, Op.run(h, n), j,
          (%St.picked.has(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), j, K.p2.snd(St.Good(Eg.Diff.defs(Ag.Found(m, Op.run(h, n)))), St.Good(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))), Ag.found.goods(m, Op.run(h, n)))) : {_ == False{} : Bool}; o : St.Out(Df.Ss(Ag.Found(m, Op.run(h, n))), j)),
          Hi.sigs.ok(h, n, j)),
        local.sigs(rest, h, n, m, K.and.r(Bool.not(Eg.Picked.has(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), j)), Eg.Picked.misses(rest, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))), u))}

# the names xs in the term of k have the same signatures, when k is not done again
def sigs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +o: St.Out(Ag.Again(m, Op.run(h, n)), k), +s: St.Sub(xs, Eg.Def.names(Ag.Def.at(Op.run(h, n), k)))) ->
  K.Same(Nv.Sig, xs, Ag.Sigs(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +r = Hi.users.ok(h, n, k, j, Na.term.ok(h, n, k, j, K.p2.fst(St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Def.names(Ag.Def.at(Op.run(h, n), k))), s)))
      Tuple{Ag.sig.stays(m, Op.run(h, n), j, Ag.not.in(Eg.Names.has(Df.Ss(Ag.Found(m, Op.run(h, n))), j), Eg.Names.has(Ag.Again(m, Op.run(h, n)), k), x => Ag.again.sig(m, Op.run(h, n), j, k, x, r), o), Hi.sigs.ok(h, n, j)),
        sigs.agree(rest, h, n, m, k, o, K.p2.snd(St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Def.names(Ag.Def.at(Op.run(h, n), k))), s))}

# Interfaces
# ----------

def iface.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Eg.Def.names(d), f, g), p: {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}) ->
  {Eg.Iface.of(d, f, t) == Eg.Iface.of(d, g, u) : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      Equal.cong(Bd.Iface, Maybe<&2, Bd.Iface>, x => Some{x}, Bd.Def.iface(f, t, d0), Bd.Def.iface(g, u, d0),
        Kn.iface.same(d0, f, g, t, u, h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Pm.Prims.at(t, _) == Pm.Prims.at(u, _) : Maybe<&2, Pm.Prim>}; p : {Pm.Prims.at(t, Bd.Def.name(d0)) == Pm.Prims.at(u, Bd.Def.name(d0)) : Maybe<&2, Pm.Prim>})))
    case None{}:
      {==}

# whether the Iface of k is the one of its def
def Iface.right(st: Eg.Engine, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Bd.Iface, j, Ag.Ifs(s)) == Eg.Iface.of(Ag.Def.at(s, j), Ag.Sigs(s), Eg.Engine.defs(s)) : Maybe<&2, Bd.Iface>}

def ifs.move(b: Bool, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Ag.Again(m, Op.run(h, n)), k) == b : Bool}, +ih: Iface.right(Op.run(h, n), k)) -> Iface.right(Mv.Move.run(m, Op.run(h, n)), k):
  match b:
    case True{}:
      If.redo.in(Ag.Again(m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Ifaces{Ag.Ifs(Op.run(h, n)), Nil{}}, k,
        e, Ag.again.once(m, Op.run(h, n)), ih, u => local.sigs(Eg.Def.names(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, Op.run(h, n)))), h, n, m, u))
    case False{}:
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Mv.Move.run(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))),
        If.redo.out(Ag.Again(m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), Eg.Ifaces{Ag.Ifs(Op.run(h, n)), Nil{}}, k, e)) :
        {_ == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, Op.run(h, n))), Mv.Move.sigs(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))) : Maybe<&2, Bd.Iface>}
      %Ag.def.stays(m, Op.run(h, n), k, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, Op.run(h, n))), k), Eg.Names.has(Ag.Again(m, Op.run(h, n)), k), x => Ag.again.def(m, Op.run(h, n), k, x), e)) :
        {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))) == Eg.Iface.of(_, Mv.Move.sigs(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))) : Maybe<&2, Bd.Iface>}
      Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))), Eg.Iface.of(Ag.Def.at(Op.run(h, n), k), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Eg.Iface.of(Ag.Def.at(Op.run(h, n), k), Mv.Move.sigs(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))), ih,
        iface.local(Ag.Def.at(Op.run(h, n), k), k, Hi.named.ok(h, n, k), Ag.Sigs(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)),
          sigs.agree(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), h, n, m, k, e, St.sub.refl(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)))),
          Pr.at.same(Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), k, Na.looked.stay(Eg.Prims.names(Eg.Engine.defs(Op.run(h, n)), k), m, Op.run(h, n), k, e, Na.looks.ok(h, n, k)))))

# FACT: each Iface is the one of its def
def ifs.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> Iface.right(Op.run(h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      ifs.move(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), rest, n, m, k, {==}, ifs.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = ifs.ok(rest, n, k)
      Hi.made.case(st => Iface.right(st, k), s, j, Op.run(rest, n), ih, +o => f => e => ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, Op.run(rest, n), pl, la, ifs.ok(rest, n, k))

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
def Uses(+o: Bd.Out, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(St.Sub(Bd.Out.names(o), ks), Homed(Ob.Obj.homes(Bd.Out.obj(o), Nil{}), ks))

# whether the object x is what m says, and uses only the names ks
def Right(x: Maybe<&2, Bd.Out>, -m: Maybe<&2, Bd.Out>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match x:
    case Some{+o}:
      K.P2({Some{o} == m : Maybe<&2, Bd.Out>}, Uses(o, ks))
    case None{}:
      Unit

def Object.right(st: Eg.Engine, k: List<&2, Word(8n)>, s: Nt.Side) -> Data:
  +t = st
  +j = k
  +r = s
  Right(Eg.Entry.out(Ag.Entry.at(t, j), r), Hi.Made(t, r, j), Eg.Entry.names(Ag.Entry.at(t, j)))

def right.move(x: Maybe<&2, Bd.Out>, +m: Maybe<&2, Bd.Out>, +w: Maybe<&2, Bd.Out>, +ks: List<&2, List<&2, Word(8n)>>, r: Right(x, m, ks), f: @+o: Bd.Out -> {Some{o} == m : Maybe<&2, Bd.Out>} -> St.Sub(Bd.Out.names(o), ks) -> {m == w : Maybe<&2, Bd.Out>}) -> Right(x, w, ks):
  match x:
    case Some{+o}:
      (+e, +u) = r
      Tuple{Equal.trans(Maybe<&2, Bd.Out>, Some{o}, m, w, e, f(o, e, K.p2.fst(St.Sub(Bd.Out.names(o), ks), Homed(Ob.Obj.homes(Bd.Out.obj(o), Nil{}), ks), u))), u}
    case None{}:
      Unit{}

# the names xs that the def k uses have the same Iface, when its object is not
# dropped
def ifs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +c: St.Out(Ag.Dropped(m, Op.run(h, n)), k), +s: St.Sub(xs, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) ->
  K.Same(Bd.Iface, xs, Ag.Ifs(Op.run(h, n)), Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +r = Hi.users.ok(h, n, k, j, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))), s))
      Tuple{Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Op.run(h, n))),
          If.redo.changed(Ag.Again(m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), Eg.Ifaces{Ag.Ifs(Op.run(h, n)), Nil{}}, j,
            Ag.not.in(Eg.Names.has(Eg.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), j), Eg.Names.has(Ag.Dropped(m, Op.run(h, n)), k), x => Us.all.here(Eg.Ifaces.changed(Ag.Redone(m, Op.run(h, n))), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty(), j, k, St.good.empty(), x, r), c))),
        ifs.agree(rest, h, n, m, k, c, K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))), s))}

def known.eta(kn: Bd.Known) -> {kn == Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _}:
      {==}

# what is made of the def k is the same, when what it comes from is
def made.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +kn: Bd.Known, +g: Nm.Trie<Nv.Sig>, +b: Nm.Trie<Bd.Iface>, +s: Nt.Side, +o: Bd.Out, +e: {Some{o} == Bd.Known.made(d, kn, s) : Maybe<&2, Bd.Out>}, h: K.Same(Nv.Sig, Eg.Def.names(d), Bd.Known.sigs(kn), g),
  i: K.Same(Bd.Iface, Bd.Out.names(o), Bd.Known.ifaces(kn), b), r: {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, k, b) : Maybe<&2, Bd.Iface>}) ->
  {Bd.Known.made(d, kn, s) == Bd.Known.made(d, Bd.Known{Bd.Known.fuel(kn), g, b}, s) : Maybe<&2, Bd.Out>}:
  match d:
    case Some{+d0}:
      %Equal.sym(Bd.Known, kn, Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn)}, known.eta(kn)) : {Some{Bd.Known.out(_, s, d0)} == Some{Bd.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b}, s, d0)} : Maybe<&2, Bd.Out>}
      Equal.cong(Bd.Out, Maybe<&2, Bd.Out>, x => Some{x}, Bd.Known.out(Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn)}, s, d0), Bd.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b}, s, d0),
        Kn.out.same(s, Bd.Known.fuel(kn), d0, Bd.Known.sigs(kn), g, Bd.Known.ifaces(kn), b, h,
          (%Na.made.names(d0, kn, s, o, Equal.sym(Maybe<&2, Bd.Out>, Some{o}, Bd.Known.made(Some{d0}, kn, s), e)) : K.Same(Bd.Iface, _, Bd.Known.ifaces(kn), b); i : K.Same(Bd.Iface, Na.Scoped(d0, kn), Bd.Known.ifaces(kn), b)),
          (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Nm.Trie.get(Bd.Iface, _, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, _, b) : Maybe<&2, Bd.Iface>}; r : {Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b) : Maybe<&2, Bd.Iface>})))
    case None{}:
      {==}

# a def that is neither done again nor dropped gives the same object as before
def made.stays(+h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +a: St.Out(Ag.Again(m, Op.run(h, n)), k), +c: St.Out(Ag.Dropped(m, Op.run(h, n)), k), +o: Bd.Out, +e: {Some{o} == Hi.Made(Op.run(h, n), s, k) : Maybe<&2, Bd.Out>}, +sub: St.Sub(Bd.Out.names(o), Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) ->
  {Hi.Made(Op.run(h, n), s, k) == Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k) : Maybe<&2, Bd.Out>}:
  %Ag.def.stays(m, Op.run(h, n), k, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, Op.run(h, n))), k), Eg.Names.has(Ag.Again(m, Op.run(h, n)), k), x => Ag.again.def(m, Op.run(h, n), k, x), a)) :
    {Hi.Made(Op.run(h, n), s, k) == Bd.Known.made(_, Eg.Engine.known(Mv.Move.run(m, Op.run(h, n))), s) : Maybe<&2, Bd.Out>}
  made.local(Ag.Def.at(Op.run(h, n), k), k, Hi.named.ok(h, n, k), Eg.Engine.known(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n))), s, o, e,
    sigs.agree(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), h, n, m, k, a, St.sub.refl(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)))),
    ifs.agree(Bd.Out.names(o), h, n, m, k, c, sub),
    Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))),
      If.redo.out(Ag.Again(m, Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), Eg.Ifaces{Ag.Ifs(Op.run(h, n)), Nil{}}, k, a)))

def object.drop(c: Bool, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +a: St.Out(Ag.Again(m, Op.run(h, n)), k), +e: {Eg.Names.has(Ag.Dropped(m, Op.run(h, n)), k) == c : Bool}, ih: Object.right(Op.run(h, n), k, s)) ->
  Right(Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))))):
  match c:
    case True{}:
      %Equal.sym(Maybe<&2, Bd.Out>, Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), s), None{}, En.drop.in(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)), k, s, e)) :
        Right(_, Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))))))
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), Ag.Entry.at(Op.run(h, n), k), En.drop.out(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)), k, e)) :
        Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(_))
      right.move(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), Hi.Made(Op.run(h, n), s, k), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), ih, +o => +x => +y => made.stays(h, n, m, k, s, a, e, o, x, y))

def object.move(b: Bool, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Eg.Names.has(Ag.Again(m, Op.run(h, n)), k) == b : Bool}, ih: Object.right(Op.run(h, n), k, s)) -> Object.right(Mv.Move.run(m, Op.run(h, n)), k, s):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), Eg.Entry.bare(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, Op.run(h, n)), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))))))),
        En.renew.in(Ag.Again(m, Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n)), Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))), k, e, Ag.again.once(m, Op.run(h, n)))) :
        Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k)))
      %Equal.sym(Maybe<&2, Bd.Out>, Eg.Entry.out(Eg.Entry.bare(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, Op.run(h, n)), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n))))))), s), None{},
        En.bare.out(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, Op.run(h, n)), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))))), s)) :
        Right(_, Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k)))
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k), Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(h, n)), Eg.Engine.entries(Op.run(h, n)))), Hi.entry.stays(m, Op.run(h, n), k, e)) :
        Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(h, n)), s, k), Eg.Entry.names(_))
      object.drop(Eg.Names.has(Ag.Dropped(m, Op.run(h, n)), k), h, n, m, k, s, e, {==}, ih)

# an entry with a new object o for the side r: this object, or an old one
def right.with(r: Nt.Side, s: Nt.Side, e: Maybe<&2, Eg.Entry>, -o: Bd.Out, -ks: List<&2, List<&2, Word(8n)>>, -m: Nt.Side -> Maybe<&2, Bd.Out>, p: Right(Some{o}, m(r), ks), q: Right(Eg.Entry.out(e, s), m(s), ks)) ->
  Right(Eg.Entry.out(Some{Eg.Entry.with(Maybe.default(&2, Eg.Entry, e, Eg.Entry.empty(Nil{})), r, o, ks)}, s), m(s), ks):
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
    case Nt.Side.call{} Nt.Side.call{} Some{Eg.Entry{_, _, _, _}}:
      p
    case Nt.Side.call{} Nt.Side.value{} Some{Eg.Entry{_, _, _, _}}:
      q
    case Nt.Side.call{} Nt.Side.tree{} Some{Eg.Entry{_, _, _, _}}:
      q
    case Nt.Side.value{} Nt.Side.call{} Some{Eg.Entry{_, _, _, _}}:
      q
    case Nt.Side.value{} Nt.Side.value{} Some{Eg.Entry{_, _, _, _}}:
      p
    case Nt.Side.value{} Nt.Side.tree{} Some{Eg.Entry{_, _, _, _}}:
      q
    case Nt.Side.tree{} Nt.Side.call{} Some{Eg.Entry{_, _, _, _}}:
      q
    case Nt.Side.tree{} Nt.Side.value{} Some{Eg.Entry{_, _, _, _}}:
      q
    case Nt.Side.tree{} Nt.Side.tree{} Some{Eg.Entry{_, _, _, _}}:
      p

# The names of an entry with a new object: those that the object uses
def sub.out(js: List<&2, List<&2, Word(8n)>>, +o: Bd.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Bd.Out.names(o))) -> St.Sub(js, Eg.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.out(o, j, st, i, K.p2.fst(St.In(Bd.Out.names(o), i), St.Sub(rest, Bd.Out.names(o)), s)), sub.out(rest, o, j, st, K.p2.snd(St.In(Bd.Out.names(o), i), St.Sub(rest, Bd.Out.names(o)), s))}

def homes.here(hs: List<&2, Nt.Home>, +r: Eg.Picked, +g: St.Good(r)) -> Homed(hs, Eg.Picked.names(Eg.Homes.names(hs, r))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.homes.keep(rest, Eg.Picked.add(k, r), k, St.add.here(k, r, g)), homes.here(rest, Eg.Picked.add(k, r), St.add.good(k, r, g))}
    case Con{Nt.Home.rt{}, +rest}:
      homes.here(rest, r, g)

def new.uses(+o: Bd.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine) -> Uses(o, Eg.Picked.names(Hi.New(o, j, st))):
  Tuple{sub.out(Bd.Out.names(o), o, j, st, St.sub.refl(Bd.Out.names(o))),
    homes.here(Ob.Obj.homes(Bd.Out.obj(o), Nil{}), Eg.Picked.adds(Bd.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(st, j)))),
      St.adds.good(Bd.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(st, j))), St.of.good(Eg.Entry.used(Ag.Entry.at(st, j)))))}

# and those that an object uses that is there already
def sub.used(js: List<&2, List<&2, Word(8n)>>, +o: Bd.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Eg.Entry.used(Ag.Entry.at(st, j)))) -> St.Sub(js, Eg.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.used(o, j, st, i, K.p2.fst(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), i), St.Sub(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s)),
        sub.used(rest, o, j, st, K.p2.snd(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), i), St.Sub(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s))}

def homed.used(hs: List<&2, Nt.Home>, +o: Bd.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: Homed(hs, Eg.Entry.used(Ag.Entry.at(st, j)))) -> Homed(hs, Eg.Picked.names(Hi.New(o, j, st))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.new.used(o, j, st, k, K.p2.fst(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), k), Homed(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s)),
        homed.used(rest, o, j, st, K.p2.snd(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), k), Homed(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s))}
    case Con{Nt.Home.rt{}, +rest}:
      homed.used(rest, o, j, st, s)

def none.some(-o: Bd.Out, e: {None{} == Some{o} : Maybe<&2, Bd.Out>}) -> Empty:
  (%e : (m => Bool.pick(Type, Maybe.is_some(&2, Bd.Out, m), Empty, Unit))(_); Unit{} : Empty)

def used.no(-G: Type, -a: Bd.Out, e: {None{} == Some{a} : Maybe<&2, Bd.Out>}) -> G:
  Empty.absurd(G, none.some(a, e))

# an entry with an object keeps its names
def used.names(e: Maybe<&2, Eg.Entry>, s: Nt.Side, -a: Bd.Out, f: {Eg.Entry.out(e, s) == Some{a} : Maybe<&2, Bd.Out>}) -> {Eg.Entry.names(e) == Eg.Entry.used(e) : List<&2, List<&2, Word(8n)>>}:
  match e s:
    case None{} Nt.Side.call{}:
      {==}
    case None{} Nt.Side.value{}:
      {==}
    case None{} Nt.Side.tree{}:
      {==}
    case Some{Eg.Entry{+ks, None{}, None{}, None{}}} Nt.Side.call{}:
      used.no({ks == Nil{} : List<&2, List<&2, Word(8n)>>}, a, f)
    case Some{Eg.Entry{+ks, None{}, None{}, None{}}} Nt.Side.value{}:
      used.no({ks == Nil{} : List<&2, List<&2, Word(8n)>>}, a, f)
    case Some{Eg.Entry{+ks, None{}, None{}, None{}}} Nt.Side.tree{}:
      used.no({ks == Nil{} : List<&2, List<&2, Word(8n)>>}, a, f)
    case Some{Eg.Entry{_, Some{_}, _, _}} _:
      {==}
    case Some{Eg.Entry{_, None{}, Some{_}, _}} _:
      {==}
    case Some{Eg.Entry{_, None{}, None{}, Some{_}}} _:
      {==}

# what is right with the old names is right with those of the entry with o
def right.names(x: Maybe<&2, Bd.Out>, -m: Maybe<&2, Bd.Out>, +o: Bd.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: Nt.Side, +ex: {Eg.Entry.out(Ag.Entry.at(st, j), s) == x : Maybe<&2, Bd.Out>}, t: Right(x, m, Eg.Entry.names(Ag.Entry.at(st, j)))) -> Right(x, m, Eg.Picked.names(Hi.New(o, j, st))):
  match x:
    case None{}:
      Unit{}
    case Some{+a}:
      (e, +u) = t
      +v = {(%used.names(Ag.Entry.at(st, j), s, a, ex) : Uses(a, _); u) : Uses(a, Eg.Entry.used(Ag.Entry.at(st, j)))}
      Tuple{e, Tuple{sub.used(Bd.Out.names(a), o, j, st, K.p2.fst(St.Sub(Bd.Out.names(a), Eg.Entry.used(Ag.Entry.at(st, j))), Homed(Ob.Obj.homes(Bd.Out.obj(a), Nil{}), Eg.Entry.used(Ag.Entry.at(st, j))), v)),
        homed.used(Ob.Obj.homes(Bd.Out.obj(a), Nil{}), o, j, st, K.p2.snd(St.Sub(Bd.Out.names(a), Eg.Entry.used(Ag.Entry.at(st, j))), Homed(Ob.Obj.homes(Bd.Out.obj(a), Nil{}), Eg.Entry.used(Ag.Entry.at(st, j))), v))}}

def object.keep(b: Bool, +o: Bd.Out, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +f: {Hi.Made(st, r, j) == Some{o} : Maybe<&2, Bd.Out>}, ih: Object.right(st, k, s)) -> Object.right(Eg.Engine.keep(o, r, j, st), k, s):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Object.right(Eg.Engine.keep(o, r, j, st), _, s)
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j)), Eg.Picked.names(Hi.New(o, j, st)), Hi.kept.names(o, r, j, st)) : Right(Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j), s), Hi.Made(st, s, j), _)
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j), Some{Hi.Kept(o, r, j, st)}, Hi.kept.here(o, r, j, st)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, j), Eg.Picked.names(Hi.New(o, j, st)))
      right.with(r, s, Ag.Entry.at(st, j), o, Eg.Picked.names(Hi.New(o, j, st)), x => Hi.Made(st, x, j),
        Tuple{Equal.sym(Maybe<&2, Bd.Out>, Hi.Made(st, r, j), Some{o}, f), new.uses(o, j, st)},
        right.names(Eg.Entry.out(Ag.Entry.at(st, j), s), Hi.Made(st, s, j), o, j, st, s, {==}, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : Object.right(st, _, s); ih : Object.right(st, j, s))))
    case False{}:
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, r, j, st), k), Ag.Entry.at(st, k), Hi.kept.other(o, r, j, st, k, e)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, k), Eg.Entry.names(_))
      ih

# FACT: each object is the one that a fresh compile of these defs would make
def objects.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +s: Nt.Side) -> Object.right(Op.run(h, n), k, s):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      object.move(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), rest, n, m, k, s, {==}, objects.ok(rest, n, k, s))
    case Con{Op.Op.made{+r, +j}, +rest}:
      +ih = objects.ok(rest, n, k, s)
      Hi.made.case(st => Object.right(st, k, s), r, j, Op.run(rest, n), ih, +o => f => e => object.keep(Sd.Name.is_eq(j, k), o, r, j, Op.run(rest, n), k, s, {==}, f, ih))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => Right(Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s), Bd.Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es))), Op.run(rest, n), pl, la, objects.ok(rest, n, k, s))
