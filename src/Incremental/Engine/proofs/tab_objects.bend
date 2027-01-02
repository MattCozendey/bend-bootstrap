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
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Wasm/Build/proofs/known.bend as Kn
import ../impl.bend as Eg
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
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# Signatures of the names in a term
# ---------------------------------

# names that the set of other signatures misses have the same signatures
def local.sigs(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +u: {Eg.Picked.misses(xs, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))) == True{} : Bool}) -> K.Same(Nv.Sig, xs, Ag.Sigs(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +o = By.bool(Eg.Picked.has(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), j), b => @h2: {Bool.not(b) == True{} : Bool} -> {b == False{} : Bool}, h2 => K.ff({True{} == False{} : Bool}, h2), h2 => {==})(K.and.l(Bool.not(Eg.Picked.has(Eg.Diff.sigs(Ag.Found(m, Op.run(h, n))), j)), Eg.Picked.misses(rest, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))), u))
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
      +p = {K.p2.fst(St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Def.names(Ag.Def.at(Op.run(h, n), k))), s) : St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j)}
      +r = Hi.users.ok(h, n, k, j, Na.term.ok(h, n, k, j, p))
      Tuple{Ag.sig.stays(m, Op.run(h, n), j, Ag.not.in(Eg.Names.has(Df.Ss(Ag.Found(m, Op.run(h, n))), j), Eg.Names.has(Ag.Again(m, Op.run(h, n)), k), x => Ag.again.sig(m, Op.run(h, n), j, k, x, p, r), o), Hi.sigs.ok(h, n, j)),
        sigs.agree(rest, h, n, m, k, o, K.p2.snd(St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Def.names(Ag.Def.at(Op.run(h, n), k))), s))}

# Interfaces
# ----------

def iface.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +fd: Bool, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Eg.Def.names(d), f, g), p: {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}) ->
  {Eg.Iface.of(d, fd, f, t) == Eg.Iface.of(d, fd, g, u) : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      Equal.cong(Bd.Iface, Maybe<&2, Bd.Iface>, x => Some{x}, Bd.Def.iface(fd, f, t, d0), Bd.Def.iface(fd, g, u, d0),
        Kn.iface.same(fd, d0, f, g, t, u, h, (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Pm.Prims.at(t, _) == Pm.Prims.at(u, _) : Maybe<&2, Pm.Prim>}; p : {Pm.Prims.at(t, Bd.Def.name(d0)) == Pm.Prims.at(u, Bd.Def.name(d0)) : Maybe<&2, Pm.Prim>})))
    case None{}:
      {==}

# whether the Iface of k is the one of its def
def Iface.right(st: Eg.Engine, k: List<&2, Word(8n)>) -> Data:
  +s = st
  +j = k
  {Nm.Trie.get(Bd.Iface, j, Ag.Ifs(s)) == Eg.Iface.of(Ag.Def.at(s, j), Bd.Known.found(Eg.Engine.known(s)), Ag.Sigs(s), Eg.Engine.defs(s)) : Maybe<&2, Bd.Iface>}

# FACT: each Iface is the one of its def
def ifs.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> Iface.right(Op.run(h, n), k):
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      By.bool.of(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), b => Iface.right(Mv.Move.run(m, Op.run(rest, n)), k), +e => If.redo.in(Ag.Again(m, Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Ag.Fd(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(rest, n))), Bd.Known.found(Eg.Engine.known(Op.run(rest, n))), Ag.Sigs(Op.run(rest, n)), Eg.Ifaces{Ag.Ifs(Op.run(rest, n)), Nil{}}, k, e, Ag.again.once(m, Op.run(rest, n)), ifs.ok(rest, n, k), u => local.sigs(Eg.Def.names(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, Op.run(rest, n)))), rest, n, m, u)), +e => (%Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Mv.Move.run(m, Op.run(rest, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(rest, n))), If.redo.out(Ag.Again(m, Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Ag.Fd(m, Op.run(rest, n)), Ag.Same(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(rest, n))), Eg.Ifaces{Ag.Ifs(Op.run(rest, n)), Nil{}}, k, e)) : {_ == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, Op.run(rest, n))), Ag.Fd(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n))) : Maybe<&2, Bd.Iface>}; %Ag.def.stays(m, Op.run(rest, n), k, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, Op.run(rest, n))), k), Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), x => Ag.again.def(m, Op.run(rest, n), k, x), e)) : {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(rest, n))) == Eg.Iface.of(_, Ag.Fd(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n))) : Maybe<&2, Bd.Iface>}; Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(rest, n))), Eg.Iface.of(Ag.Def.at(Op.run(rest, n), k), Bd.Known.found(Eg.Engine.known(Op.run(rest, n))), Ag.Sigs(Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n))), Eg.Iface.of(Ag.Def.at(Op.run(rest, n), k), Ag.Fd(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n))), ifs.ok(rest, n, k), Equal.trans(Maybe<&2, Bd.Iface>, Eg.Iface.of(Ag.Def.at(Op.run(rest, n), k), Bd.Known.found(Eg.Engine.known(Op.run(rest, n))), Ag.Sigs(Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n))), Eg.Iface.of(Ag.Def.at(Op.run(rest, n), k), Ag.Fd(m, Op.run(rest, n)), Ag.Sigs(Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n))), Eg.Iface.of(Ag.Def.at(Op.run(rest, n), k), Ag.Fd(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n))), Ag.fd.stays(m, Op.run(rest, n), k, Ag.Sigs(Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n)), e), iface.local(Ag.Def.at(Op.run(rest, n), k), k, Hi.named.ok(rest, n, k), Ag.Fd(m, Op.run(rest, n)), Ag.Sigs(Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), sigs.agree(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)), rest, n, m, k, e, St.sub.refl(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)))), Pr.at.same(Eg.Engine.defs(Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), k, Na.looked.stay(Eg.Prims.names(Eg.Engine.defs(Op.run(rest, n)), k), m, Op.run(rest, n), k, e, St.sub.refl(Eg.Prims.names(Eg.Engine.defs(Op.run(rest, n)), k)), Na.looks.ok(rest, n, k))))))))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = ifs.ok(rest, n, k)
      Hi.made.rest(rt => ds => kn => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), Bd.Known.found(kn), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, ds), Bd.Known.found(kn), Bd.Known.sigs(kn), ds) : Maybe<&2, Bd.Iface>}, Op.run(rest, n), pl, la, ifs.ok(rest, n, k))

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
def Uses(+o: Bui.Out, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K.P2(St.Sub(Bui.Out.names(o), ks), Homed(Ob.Obj.homes(Bui.Out.obj(o), Nil{}), ks))

# whether the object x is what m says, and uses only the names ks
def Right(x: Maybe<&2, Bui.Out>, -m: Maybe<&2, Bui.Out>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match x:
    case Some{+o}:
      K.P2({x == m : Maybe<&2, Bui.Out>}, Uses(o, ks))
    case None{}:
      Unit

def Object.right(st: Eg.Engine, k: List<&2, Word(8n)>, s: Nt.Side) -> Data:
  +t = st
  +j = k
  +r = s
  Right(Eg.Entry.out(Ag.Entry.at(t, j), r), Hi.Made(t, r, j), Eg.Entry.names(Ag.Entry.at(t, j)))

def iface.stays(wide: Bool, +st: Eg.Engine, +ks: List<&2, List<&2, Word(8n)>>, +cs: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Bui.Out, +i: List<&2, Word(8n)>, +eo: {Eg.Entry.out(Ag.Entry.at(st, k), s) == Some{o} : Maybe<&2, Bui.Out>}, +n: St.In(Bui.Out.names(o), i),
  +c: St.Out(Eg.Names.dropped(wide, ks, cs, Eg.Engine.entries(st)), k), f: St.In(cs, i) -> St.In(ks, k)) -> St.Out(cs, i):
  match wide:
    case False{}:
      Ag.not.in(Eg.Names.has(cs, i), Eg.Names.has(ks, k), f, c)
    case True{}:
      By.bool.of(Eg.Names.has(ks, k), uses => St.Out(cs, i), eu => Ag.not.in(Eg.Names.has(cs, i), Eg.Names.has(Eg.Names.hit(ks, Eg.Picked.of(cs), Eg.Engine.entries(st)), k), x => Pk.hit.here(ks, Eg.Picked.of(cs), Eg.Engine.entries(st), k, eu, Pk.entry.hit(Ag.Entry.at(st, k), s, o, Eg.Picked.of(cs), i, eo, n, Ag.picked.in(Eg.Picked.of(cs), i, St.of.good(cs), St.of.here(cs, i, x)))), c), eu => Ag.not.in(Eg.Names.has(cs, i), Eg.Names.has(ks, k), f, eu))

# the names xs that the object o of the def k comes from have the same Iface, when it is not
# dropped
def ifs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Bui.Out, +eo: {Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == Some{o} : Maybe<&2, Bui.Out>}, +c: St.Out(Ag.Dropped(m, Op.run(h, n)), k),
  +u: St.Sub(xs, Bui.Out.names(o)), +q: St.Sub(xs, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) ->
  K.Same(Bd.Iface, xs, Ag.Ifs(Op.run(h, n)), Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +st = Op.run(h, n)
      +r = Hi.users.ok(h, n, k, j, K.p2.fst(St.In(Eg.Entry.names(Ag.Entry.at(st, k)), j), St.Sub(rest, Eg.Entry.names(Ag.Entry.at(st, k))), q))
      Tuple{Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Ag.Redone(m, st))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(st)),
          If.redo.changed(Ag.Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Ag.Fd(m, st), Ag.Same(m, st), Mv.Move.sigs(m, st), Eg.Diff.sigs(Ag.Found(m, st)), Eg.Ifaces{Ag.Ifs(st), Nil{}}, j,
            iface.stays(Eg.Engine.is_wide(st), st, Ag.Marked(m, st), Eg.Ifaces.changed(Ag.Redone(m, st)), k, s, o, j, eo, K.p2.fst(St.In(Bui.Out.names(o), j), St.Sub(rest, Bui.Out.names(o)), u), c,
              x => Us.all.here(Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(st), Eg.Picked.empty(), j, k, St.good.empty(), x, r)))),
        ifs.agree(rest, h, n, m, k, s, o, eo, c, K.p2.snd(St.In(Bui.Out.names(o), j), St.Sub(rest, Bui.Out.names(o)), u), K.p2.snd(St.In(Eg.Entry.names(Ag.Entry.at(st, k)), j), St.Sub(rest, Eg.Entry.names(Ag.Entry.at(st, k))), q))}

def known.eta(kn: Bd.Known) -> {kn == Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _, _}:
      {==}

# what is made of the def k is the same, when what it comes from is
def made.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +kn: Bd.Known, +g: Nm.Trie<Nv.Sig>, +b: Nm.Trie<Bd.Iface>, +gd: Bool, +s: Nt.Side, +o: Bui.Out, +e: {Some{o} == Bui.Known.made(d, kn, s) : Maybe<&2, Bui.Out>}, h: K.Same(Nv.Sig, Eg.Def.names(d), Bd.Known.sigs(kn), g),
  i: K.Same(Bd.Iface, Bui.Out.names(o), Bd.Known.ifaces(kn), b), r: {Nm.Trie.get(Bd.Iface, k, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, k, b) : Maybe<&2, Bd.Iface>}, fq: {Bd.Known.found(kn) == gd : Bool}) ->
  {Bui.Known.made(d, kn, s) == Bui.Known.made(d, Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s) : Maybe<&2, Bui.Out>}:
  match d:
    case Some{+d0}:
      %Equal.sym(Bd.Known, kn, Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)}, known.eta(kn)) : {Some{Bui.Known.out(_, s, d0)} == Some{Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0)} : Maybe<&2, Bui.Out>}
      Equal.cong(Bui.Out, Maybe<&2, Bui.Out>, x => Some{x}, Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)}, s, d0), Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0),
        Kn.out.same(s, Bd.Known.fuel(kn), d0, Bd.Known.sigs(kn), g, Bd.Known.ifaces(kn), b, Bd.Known.found(kn), gd, h,
          (%Na.made.names(d0, kn, s, o, Equal.sym(Maybe<&2, Bui.Out>, Some{o}, Bui.Known.made(d, kn, s), e)) : K.Same(Bd.Iface, _, Bd.Known.ifaces(kn), b); i : K.Same(Bd.Iface, Na.Scoped(d0, kn), Bd.Known.ifaces(kn), b)),
          (%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Nm.Trie.get(Bd.Iface, _, Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, _, b) : Maybe<&2, Bd.Iface>}; r : {Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), Bd.Known.ifaces(kn)) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b) : Maybe<&2, Bd.Iface>}), fq))
    case None{}:
      {==}

# The names of an entry with a new object: those that the object uses
def sub.out(js: List<&2, List<&2, Word(8n)>>, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Bui.Out.names(o))) -> St.Sub(js, Eg.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.out(o, j, st, i, K.p2.fst(St.In(Bui.Out.names(o), i), St.Sub(rest, Bui.Out.names(o)), s)), sub.out(rest, o, j, st, K.p2.snd(St.In(Bui.Out.names(o), i), St.Sub(rest, Bui.Out.names(o)), s))}

def homes.here(hs: List<&2, Nt.Home>, +r: Eg.Picked, +g: St.Good(r)) -> Homed(hs, Eg.Picked.names(Eg.Homes.names(hs, r))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.homes.keep(rest, Eg.Picked.add(k, r), k, St.add.here(k, r, g)), homes.here(rest, Eg.Picked.add(k, r), St.add.good(k, r, g))}
    case Con{Nt.Home.rt{}, +rest}:
      homes.here(rest, r, g)

def Fit.is_all(f: Eg.Fit) -> Bool:
  match f:
    case Eg.Fit.all{}:
      True{}
    case _:
      False{}

def Fit.is_no(f: Eg.Fit) -> Bool:
  match f:
    case Eg.Fit.no{}:
      True{}
    case _:
      False{}

def picked.in(+r: Eg.Picked, +g: St.Good(r), +k: List<&2, Word(8n)>, e: {Eg.Picked.has(r, k) == True{} : Bool}) -> St.In(Eg.Picked.names(r), k):
  Equal.trans(Bool, Eg.Names.has(Eg.Picked.names(r), k), Eg.Picked.has(r, k), True{}, Equal.sym(Bool, Eg.Picked.has(r, k), Eg.Names.has(Eg.Picked.names(r), k), St.picked.has(r, k, g)), e)

# after the name of the def itself the names do not all fit
def own.not(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Eg.Picked) -> {Fit.is_all(Eg.Homes.fit(hs, k, r, Eg.Fit.own{})) == False{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{_, +j}, +rest}:
      {\{True: _ => own.not(rest, k, r); \{False: \{True: own.not(rest, k, r); \{False: {==}; \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> {Fit.is_all(Eg.Fit.with(b2, u => c2, Eg.Fit.own{}, f => Eg.Homes.fit(rest, k, r, f))) == False{} : Bool}}(Eg.Picked.has(r, j), Sd.Name.is_eq(j, k))
    case Con{Nt.Home.rt{}, +rest}:
      own.not(rest, k, r)

# they all fit, so each home has one of the names
def homes.all(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Eg.Picked, +g: St.Good(r), +e: {Fit.is_all(Eg.Homes.fit(hs, k, r, Eg.Fit.all{})) == True{} : Bool}) -> Homed(hs, Eg.Picked.names(r)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      {\{True: _ => eb2 => e2 => Tuple{picked.in(r, g, j, eb2), homes.all(rest, k, r, g, e2)}; \{False: \{True: eb2 => e2 => K.ft(K.P2(St.In(Eg.Picked.names(r), j), Homed(rest, Eg.Picked.names(r))), Equal.trans(Bool, True{}, Fit.is_all(Eg.Homes.fit(rest, k, r, Eg.Fit.own{})), False{}, Equal.sym(Bool, Fit.is_all(Eg.Homes.fit(rest, k, r, Eg.Fit.own{})), True{}, e2), own.not(rest, k, r))); \{False: eb2 => e2 => K.ff(K.P2(St.In(Eg.Picked.names(r), j), Homed(rest, Eg.Picked.names(r))), e2); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @eb2: {Eg.Picked.has(r, j) == b2 : Bool} -> @e2: {Fit.is_all(Eg.Fit.with(b2, u => c2, Eg.Fit.all{}, f => Eg.Homes.fit(rest, k, r, f))) == True{} : Bool} -> K.P2(St.In(Eg.Picked.names(r), j), Homed(rest, Eg.Picked.names(r)))}(Eg.Picked.has(r, j), Sd.Name.is_eq(j, k), {==}, e)
    case Con{Nt.Home.rt{}, +rest}:
      homes.all(rest, k, r, g, e)

# with the name of the def itself they do
def homes.mine(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Eg.Picked, +g: St.Good(r), +f: Eg.Fit, +e: {Fit.is_no(Eg.Homes.fit(hs, k, r, f)) == False{} : Bool}) -> Homed(hs, Eg.Picked.names(Eg.Picked.add(k, r))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      {\{True: _ => eb2 => ec2 => e2 => Tuple{St.add.keep(k, r, j, picked.in(r, g, j, eb2)), homes.mine(rest, k, r, g, f, e2)}; \{False: \{True: eb2 => ec2 => e2 => Tuple{(%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, ec2)) : St.In(Eg.Picked.names(Eg.Picked.add(k, r)), _); St.add.here(k, r, g)), homes.mine(rest, k, r, g, Eg.Fit.own{}, e2)}; \{False: eb2 => ec2 => e2 => K.ft(K.P2(St.In(Eg.Picked.names(Eg.Picked.add(k, r)), j), Homed(rest, Eg.Picked.names(Eg.Picked.add(k, r)))), e2); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @eb2: {Eg.Picked.has(r, j) == b2 : Bool} -> @ec2: {Sd.Name.is_eq(j, k) == c2 : Bool} -> @e2: {Fit.is_no(Eg.Fit.with(b2, u => c2, f, x2 => Eg.Homes.fit(rest, k, r, x2))) == False{} : Bool} -> K.P2(St.In(Eg.Picked.names(Eg.Picked.add(k, r)), j), Homed(rest, Eg.Picked.names(Eg.Picked.add(k, r))))}(Eg.Picked.has(r, j), Sd.Name.is_eq(j, k), {==}, {==}, e)
    case Con{Nt.Home.rt{}, +rest}:
      homes.mine(rest, k, r, g, f, e)

# and those that an object uses that is there already
def sub.used(js: List<&2, List<&2, Word(8n)>>, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Eg.Entry.used(Ag.Entry.at(st, j)))) -> St.Sub(js, Eg.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      Tuple{Na.new.used(o, j, st, i, K.p2.fst(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), i), St.Sub(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s)),
        sub.used(rest, o, j, st, K.p2.snd(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), i), St.Sub(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s))}

def homed.used(hs: List<&2, Nt.Home>, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: Homed(hs, Eg.Entry.used(Ag.Entry.at(st, j)))) -> Homed(hs, Eg.Picked.names(Hi.New(o, j, st))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      Tuple{Na.new.used(o, j, st, k, K.p2.fst(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), k), Homed(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s)),
        homed.used(rest, o, j, st, K.p2.snd(St.In(Eg.Entry.used(Ag.Entry.at(st, j)), k), Homed(rest, Eg.Entry.used(Ag.Entry.at(st, j))), s))}
    case Con{Nt.Home.rt{}, +rest}:
      homed.used(rest, o, j, st, s)

def used.no(-G: Type, -a: Bui.Out, e: {None{} == Some{a} : Maybe<&2, Bui.Out>}) -> G:
  Empty.absurd(G, (%e : (m => Bool.pick(Type, Maybe.is_some(&2, Bui.Out, m), Empty, Unit))(_); Unit{} : Empty))

# an entry with an object keeps its names
def used.names(e: Maybe<&2, Eg.Entry>, s: Nt.Side, -a: Bui.Out, f: {Eg.Entry.out(e, s) == Some{a} : Maybe<&2, Bui.Out>}) -> {Eg.Entry.names(e) == Eg.Entry.used(e) : List<&2, List<&2, Word(8n)>>}:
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

# what the engine would make is the same
def made.kept(+o: Bui.Out, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +s: Nt.Side) -> {Hi.Made(Eg.Engine.keep(o, r, j, st), s, k) == Hi.Made(st, s, k) : Maybe<&2, Bui.Out>}:
  Hi.keep.rest(rt => ds => kn => ws => {Bui.Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s) == Hi.Made(st, s, k) : Maybe<&2, Bui.Out>}, o, r, j, st, {==})

def object.keep(b: Bool, +o: Bui.Out, +r: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +s: Nt.Side, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +f: {Hi.Made(st, r, j) == Some{o} : Maybe<&2, Bui.Out>}, ih: Object.right(st, k, s)) -> Object.right(Eg.Engine.keep(o, r, j, st), k, s):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : Object.right(Eg.Engine.keep(o, r, j, st), _, s)
      %Equal.sym(Maybe<&2, Bui.Out>, Hi.Made(Eg.Engine.keep(o, r, j, st), s, j), Hi.Made(st, s, j), made.kept(o, r, j, st, j, s)) : Right(Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j), s), _, Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j)))
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j)), Eg.Picked.names(Hi.New(o, j, st)), Hi.kept.names(o, r, j, st)) : Right(Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j), s), Hi.Made(st, s, j), _)
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, r, j, st), j), Some{Hi.Kept(o, r, j, st)}, Hi.kept.here(o, r, j, st)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, j), Eg.Picked.names(Hi.New(o, j, st)))
      {\{Nt.Side.call: \{Nt.Side.call: \{None: p2 => q2 => p2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => p2; \{}}; \{}}}; \{Nt.Side.value: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.tree: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{}}}}; \{Nt.Side.value: \{Nt.Side.call: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.value: \{None: p2 => q2 => p2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => p2; \{}}; \{}}}; \{Nt.Side.tree: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{}}}}; \{Nt.Side.tree: \{Nt.Side.call: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.value: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.tree: \{None: p2 => q2 => p2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => p2; \{}}; \{}}}; \{}}}}; \{}}}} : @r2: Nt.Side -> @s2: Nt.Side -> @e2: Maybe<&2, Eg.Entry> -> @p2: Right(Some{o}, Hi.Made(st, r2, j), Eg.Picked.names(Hi.New(o, j, st))) -> @q2: Right(Eg.Entry.out(e2, s2), Hi.Made(st, s2, j), Eg.Picked.names(Hi.New(o, j, st))) -> Right(Eg.Entry.out(Some{Eg.Entry.with(Maybe.default(&2, Eg.Entry, e2, Eg.Entry.empty(Nil{})), r2, o, Eg.Picked.names(Hi.New(o, j, st)))}, s2), Hi.Made(st, s2, j), Eg.Picked.names(Hi.New(o, j, st)))}(r, s, Ag.Entry.at(st, j), Tuple{Equal.sym(Maybe<&2, Bui.Out>, Hi.Made(st, r, j), Some{o}, f), Tuple{sub.out(Bui.Out.names(o), o, j, st, St.sub.refl(Bui.Out.names(o))), {\{Eg.Fit.all: e22 => homes.all(Hi.Homes(o), j, Hi.From(o, j, st), Hi.from.good(o, j, st), Equal.cong(Eg.Fit, Bool, x => Fit.is_all(x), Hi.Fits(o, j, st), Eg.Fit.all{}, e22)); \{Eg.Fit.own: e22 => homes.mine(Hi.Homes(o), j, Hi.From(o, j, st), Hi.from.good(o, j, st), Eg.Fit.all{}, Equal.cong(Eg.Fit, Bool, x => Fit.is_no(x), Hi.Fits(o, j, st), Eg.Fit.own{}, e22)); \{Eg.Fit.no: e22 => homes.here(Hi.Homes(o), Hi.From(o, j, st), Hi.from.good(o, j, st)); \{}}}} : @f2: Eg.Fit -> @e22: {Hi.Fits(o, j, st) == f2 : Eg.Fit} -> Homed(Hi.Homes(o), Eg.Picked.names(Hi.New.if(f2, o, j, st)))}(Hi.Fits(o, j, st), {==})}}, {\{None: +ex2 => t2 => Unit{}; \{Some: +a => +ex2 => \{Tuple: e3 => +u => (+v = {(%used.names(Ag.Entry.at(st, j), s, a, ex2) : Uses(a, _); u) : Uses(a, Eg.Entry.used(Ag.Entry.at(st, j)))}; Tuple{e3, Tuple{sub.used(Bui.Out.names(a), o, j, st, K.p2.fst(St.Sub(Bui.Out.names(a), Eg.Entry.used(Ag.Entry.at(st, j))), Homed(Ob.Obj.homes(Bui.Out.obj(a), Nil{}), Eg.Entry.used(Ag.Entry.at(st, j))), v)), homed.used(Ob.Obj.homes(Bui.Out.obj(a), Nil{}), o, j, st, K.p2.snd(St.Sub(Bui.Out.names(a), Eg.Entry.used(Ag.Entry.at(st, j))), Homed(Ob.Obj.homes(Bui.Out.obj(a), Nil{}), Eg.Entry.used(Ag.Entry.at(st, j))), v))}}); \{}}; \{}}} : @x2: Maybe<&2, Bui.Out> -> @+ex2: {Eg.Entry.out(Ag.Entry.at(st, j), s) == x2 : Maybe<&2, Bui.Out>} -> @t2: Right(x2, Hi.Made(st, s, j), Eg.Entry.names(Ag.Entry.at(st, j))) -> Right(x2, Hi.Made(st, s, j), Eg.Picked.names(Hi.New(o, j, st)))}(Eg.Entry.out(Ag.Entry.at(st, j), s), {==}, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : Object.right(st, _, s); ih : Object.right(st, j, s))))
    case False{}:
      %Equal.sym(Maybe<&2, Bui.Out>, Hi.Made(Eg.Engine.keep(o, r, j, st), s, k), Hi.Made(st, s, k), made.kept(o, r, j, st, k, s)) : Right(Eg.Entry.out(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), k), s), _, Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, r, j, st), k)))
      %Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, r, j, st), k), Ag.Entry.at(st, k), Hi.kept.other(o, r, j, st, k, e)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, k), Eg.Entry.names(_))
      ih

# FACT: each object is the one that a fresh compile of these defs would make
def objects.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +s: Nt.Side) -> Object.right(Op.run(h, n), k, s):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      By.bool.of(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), b => Object.right(Mv.Move.run(m, Op.run(rest, n)), k, s), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k), Eg.Entry.bare(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, Op.run(rest, n)), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n))))))), En.renew.in(Ag.Again(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n))), k, e3, Ag.again.once(m, Op.run(rest, n)))) : Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k))); %Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Eg.Entry.bare(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, Op.run(rest, n)), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n))))))), s), None{}, En.bare.out(Eg.Picked.names(En.Renewed(Mv.Move.defs(m, Op.run(rest, n)), k, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))))), s)) : Right(_, Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k))); Unit{}), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k), Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))), Hi.entry.stays(m, Op.run(rest, n), k, e3)) : Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(_)); By.bool.of(Eg.Names.has(Ag.Dropped(m, Op.run(rest, n)), k), c => Right(Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))), s), Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))))), +e2 => (%Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))), s), None{}, En.drop.in(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)), k, s, e2)) : Right(_, Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))))); Unit{}), +e2 => (%Equal.sym(Maybe<&2, Eg.Entry>, Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)))), Ag.Entry.at(Op.run(rest, n), k), En.drop.out(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n)), k, e2)) : Right(Eg.Entry.out(_, s), Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(_)); {\{Some: +o3 => ex2 => \{Tuple: +e4 => +u => Tuple{Equal.trans(Maybe<&2, Bui.Out>, Some{o3}, Hi.Made(Op.run(rest, n), s, k), Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), e4, (%Ag.def.stays(m, Op.run(rest, n), k, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, Op.run(rest, n))), k), Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), x => Ag.again.def(m, Op.run(rest, n), k, x), e3)) : {Hi.Made(Op.run(rest, n), s, k) == Bui.Known.made(_, Eg.Engine.known(Mv.Move.run(m, Op.run(rest, n))), s) : Maybe<&2, Bui.Out>}; Ag.fd.or.none(m, Op.run(rest, n), k, {Hi.Made(Op.run(rest, n), s, k) == Bui.Known.made(Ag.Def.at(Op.run(rest, n), k), Eg.Engine.known(Mv.Move.run(m, Op.run(rest, n))), s) : Maybe<&2, Bui.Out>}, e3, +fq => made.local(Ag.Def.at(Op.run(rest, n), k), k, Hi.named.ok(rest, n, k), Eg.Engine.known(Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Eg.Ifaces.trie(Ag.Redone(m, Op.run(rest, n))), Bd.Known.found(Eg.Engine.known(Mv.Move.run(m, Op.run(rest, n)))), s, o3, e4, sigs.agree(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)), rest, n, m, k, e3, St.sub.refl(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)))), ifs.agree(Bui.Out.names(o3), rest, n, m, k, s, o3, ex2, e2, St.sub.refl(Bui.Out.names(o3)), K.p2.fst(St.Sub(Bui.Out.names(o3), Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k))), Homed(Ob.Obj.homes(Bui.Out.obj(o3), Nil{}), Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k))), u)), Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Ag.Redone(m, Op.run(rest, n)))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(rest, n))), If.redo.out(Ag.Again(m, Op.run(rest, n)), Eg.Engine.defs(Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Ag.Fd(m, Op.run(rest, n)), Ag.Same(m, Op.run(rest, n)), Mv.Move.sigs(m, Op.run(rest, n)), Eg.Diff.sigs(Ag.Found(m, Op.run(rest, n))), Eg.Ifaces{Ag.Ifs(Op.run(rest, n)), Nil{}}, k, e3)), fq), nz => (%Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(Op.run(rest, n), k), None{}, nz) : {Bui.Known.made(_, Eg.Engine.known(Op.run(rest, n)), s) == Bui.Known.made(_, Eg.Engine.known(Mv.Move.run(m, Op.run(rest, n))), s) : Maybe<&2, Bui.Out>}; {==})))), u}; \{}}; \{None: ex2 => r2 => Unit{}; \{}}} : @x2: Maybe<&2, Bui.Out> -> @ex2: {Eg.Entry.out(Ag.Entry.at(Op.run(rest, n), k), s) == x2 : Maybe<&2, Bui.Out>} -> @r2: Right(x2, Hi.Made(Op.run(rest, n), s, k), Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k))) -> Right(x2, Hi.Made(Mv.Move.run(m, Op.run(rest, n)), s, k), Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)))}(Eg.Entry.out(Ag.Entry.at(Op.run(rest, n), k), s), {==}, objects.ok(rest, n, k, s))))))
    case Con{Op.Op.made{+r, +j}, +rest}:
      +ih = objects.ok(rest, n, k, s)
      Hi.made.case(st => Object.right(st, k, s), r, j, Op.run(rest, n), ih, +o => f => e => object.keep(Sd.Name.is_eq(j, k), o, r, j, Op.run(rest, n), k, s, {==}, f, ih))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => Right(Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s), Bui.Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es))), Op.run(rest, n), pl, la, objects.ok(rest, n, k, s))
