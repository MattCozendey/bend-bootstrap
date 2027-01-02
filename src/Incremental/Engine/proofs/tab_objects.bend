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
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Compiler/Build/proofs/code.bend as Cod
import ../../../Compiler/Face/impl.bend as Imp
import ../../../Compiler/Build/proofs/scope.bend as Sco
import ./terms.bend as Te
import ../../../Compiler/Build/proofs/scope_run.bend as Sco2

# Signatures of the names in a term
# ---------------------------------

# names that the set of other signatures misses have the same signatures

def local.sigs(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +u: K1.Yes(Eg.Picked.misses(xs, Eg.Diff.sigs(Ag.Found(m, Op.run(h, n)))))) -> K.Same(Nv.Sig, xs, Ag.Sigs(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +t2 = Ag.Found(m, Op.run(h, n))
      +t1 = Eg.Diff.sigs(t2)
      +o = By.bool(Eg.Picked.has(t1, j), b => @h2: K1.Yes(Bool.not(b)) -> K1.No(b), h2 => K1.ff(K1.No(True{}), h2), h2 => {==})(K1.and.l(Bool.not(Eg.Picked.has(t1, j)), Eg.Picked.misses(rest, t1), u))
      Tuple{Ag.sig.stays(m, Op.run(h, n), j,
          (%St.picked.has(t1, j, K1.p2.snd(St.Good(Eg.Diff.defs(t2)), St.Good(t1), Ag.found.goods(m, Op.run(h, n)))) : K1.No(_); o : St.Out(Df.Ss(t2), j)),
          Hi.sigs.ok(h, n, j)),
        local.sigs(rest, h, n, m, K1.and.r(Bool.not(Eg.Picked.has(t1, j)), Eg.Picked.misses(rest, t1), u))}

# the names xs in the term of k have the same signatures, when k is not done again
def sigs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +o: St.Out(Ag.Again(m, Op.run(h, n)), k), +s: St.Sub(xs, Eg.Def.names(Ag.Def.at(Op.run(h, n), k)))) ->
  K.Same(Nv.Sig, xs, Ag.Sigs(Op.run(h, n)), Mv.Move.sigs(m, Op.run(h, n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +p = {K1.p2.fst(St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Def.names(Ag.Def.at(Op.run(h, n), k))), s) : St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j)}
      +r = Hi.users.ok(h, n, k, j, Na.term.ok(h, n, k, j, p))
      Tuple{Ag.sig.stays(m, Op.run(h, n), j, Bo.not.in(Sd.Names.has(Df.Ss(Ag.Found(m, Op.run(h, n))), j), Sd.Names.has(Ag.Again(m, Op.run(h, n)), k), x => Ag.again.sig(m, Op.run(h, n), j, k, x, p, r), o), Hi.sigs.ok(h, n, j)),
        sigs.agree(rest, h, n, m, k, o, K1.p2.snd(St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), j), St.Sub(rest, Eg.Def.names(Ag.Def.at(Op.run(h, n), k))), s))}

# Interfaces
# ----------

def iface.local(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +fd: Bool, +f: Nm.Trie<Nv.Sig>, +g: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, h: K.Same(Nv.Sig, Eg.Def.names(d), f, g), p: {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}) ->
  {Eg.Iface.of(d, fd, f, t) == Eg.Iface.of(d, fd, g, u) : Maybe<&2, Bd.Iface>}:
  match d:
    case Some{+d0}:
      -t2 = Bd.Def.name(d0)
      -t1 = Bd.Def.iface(fd, f, t, d0)
      %{(%Cod.whole.same(fd, d0, f, g, h) : {t1 == Bd.Iface.of(Imp.Def.info(d0, x => _, Pm.Prims.at(u, t2)), d0) : Bd.Iface}; %{(%Equal.sym(List<&2, Word(8n)>, t2, k, nm) : {Pm.Prims.at(t, _) == Pm.Prims.at(u, _) : Maybe<&2, Pm.Prim>}; p : {Pm.Prims.at(t, t2) == Pm.Prims.at(u, t2) : Maybe<&2, Pm.Prim>}) : {Pm.Prims.at(t, t2) == Pm.Prims.at(u, t2) : Maybe<&2, Pm.Prim>}} : {t1 == Bd.Iface.of(Imp.Def.info(d0, x => Bd.Def.code(fd, f, d0), _), d0) : Bd.Iface}; {==}) : {t1 == Bd.Def.iface(fd, g, u, d0) : Bd.Iface}} : {Some{t1} == Some{_} : Maybe<&2, Bd.Iface>}
      {==}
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
      +t1 = Op.run(rest, n)
      +t6 = Ag.Again(m, t1)
      +t5 = Mv.Move.sigs(m, t1)
      +t4 = Eg.Engine.defs(t1)
      -t3 = Nm.Trie.get(Bd.Iface, k, Ag.Ifs(t1))
      +t2 = Mv.Move.defs(m, t1)
      By.bool.of(Sd.Names.has(t6, k), b => Iface.right(Mv.Move.run(m, t1), k), +e => If.redo.in(t6, t4, t2, Ag.Fd(m, t1), t5, Eg.Diff.sigs(Ag.Found(m, t1)), Op.found.known(rest, n), Ag.Sigs(t1), Eg.Ifaces{Ag.Ifs(t1), Nil{}}, k, e, Ag.again.once(m, t1), ifs.ok(rest, n, k), u => local.sigs(Eg.Def.names(Nm.Trie.get(Bk.Def, k, t2)), rest, n, m, u)), +e => (%Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Mv.Move.run(m, t1))), t3, If.redo.out(t6, t4, t2, Ag.Fd(m, t1), Ag.Same(m, t1), t5, Eg.Diff.sigs(Ag.Found(m, t1)), Eg.Ifaces{Ag.Ifs(t1), Nil{}}, k, e)) : {_ == Eg.Iface.of(Nm.Trie.get(Bk.Def, k, t2), Ag.Fd(m, t1), t5, t2) : Maybe<&2, Bd.Iface>}; %Ag.def.stays(m, t1, k, Bo.not.in(Sd.Names.has(Df.Ds(Ag.Found(m, t1)), k), Sd.Names.has(t6, k), x => Ag.again.def(m, t1, k, x), e)) : {t3 == Eg.Iface.of(_, Ag.Fd(m, t1), t5, t2) : Maybe<&2, Bd.Iface>}; (%iface.local(Ag.Def.at(t1, k), k, Hi.named.ok(rest, n, k), Ag.Fd(m, t1), Ag.Sigs(t1), t5, t4, t2, sigs.agree(Eg.Def.names(Ag.Def.at(t1, k)), rest, n, m, k, e, St.sub.refl(Eg.Def.names(Ag.Def.at(t1, k)))), Pr.at.same(t4, t2, k, Na.looked.stay(Eg.Prims.names(t4, k), m, t1, k, e, St.sub.refl(Eg.Prims.names(t4, k)), Na.looks.ok(rest, n, k)))) : {t3 == _ : Maybe<&2, Bd.Iface>}; %{(+t12 = Bd.Known.found(Eg.Engine.known(t1)); By.bool.of(Ag.Same(m, t1), c => @o2: St.Out(Eg.Engine.redo(c, Ag.Inside(m, t1), t1, Mv.Move.defs(m, t1)), k) -> {Eg.Iface.of(Ag.Def.at(t1, k), t12, Ag.Sigs(t1), t4) == Eg.Iface.of(Ag.Def.at(t1, k), Ag.Fd(m, t1), Ag.Sigs(t1), t4) : Maybe<&2, Bd.Iface>}, e2 => o2 => Equal.cong(Bool, Maybe<&2, Bd.Iface>, x => Eg.Iface.of(Ag.Def.at(t1, k), x, Ag.Sigs(t1), t4), t12, Ag.Fd(m, t1), If.fd.eq(Ag.Fd(m, t1), t12, e2)), e2 => o2 => (%Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(t1, k), None{}, Ag.none.before(m, t1, k, o2)) : {Eg.Iface.of(_, t12, Ag.Sigs(t1), t4) == Eg.Iface.of(_, Ag.Fd(m, t1), Ag.Sigs(t1), t4) : Maybe<&2, Bd.Iface>}; {==}))(e)) : {Eg.Iface.of(Ag.Def.at(t1, k), Bd.Known.found(Eg.Engine.known(t1)), Ag.Sigs(t1), t4) == Eg.Iface.of(Ag.Def.at(t1, k), Ag.Fd(m, t1), Ag.Sigs(t1), t4) : Maybe<&2, Bd.Iface>}} : {t3 == _ : Maybe<&2, Bd.Iface>}; ifs.ok(rest, n, k))))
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
      K1.P2(St.In(ks, k), Homed(rest, ks))
    case Con{Nt.Home.rt{}, rest}:
      Homed(rest, ks)

# the object o comes from some of the names ks, and names no others
def Uses(+o: Bui.Out, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  K1.P2(St.Sub(Bui.Out.names(o), ks), Homed(Ob.Obj.homes(Bui.Out.obj(o), Nil{}), ks))

# whether the object x is what m says, and uses only the names ks
def Right(x: Maybe<&2, Bui.Out>, -m: Maybe<&2, Bui.Out>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match x:
    case Some{+o}:
      K1.P2({x == m : Maybe<&2, Bui.Out>}, Uses(o, ks))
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
      Bo.not.in(Sd.Names.has(cs, i), Sd.Names.has(ks, k), f, c)
    case True{}:
      +t1 = Eg.Picked.of(cs)
      By.bool.of(Sd.Names.has(ks, k), uses => St.Out(cs, i), eu => Bo.not.in(Sd.Names.has(cs, i), Sd.Names.has(Eg.Names.hit(ks, t1, Eg.Engine.entries(st)), k), x => Pk.hit.here(ks, t1, Eg.Engine.entries(st), k, eu, Pk.entry.hit(Ag.Entry.at(st, k), s, o, t1, i, eo, n, Ag.picked.in(t1, i, St.of.good(cs), St.of.here(cs, i, x)))), c), eu => Bo.not.in(Sd.Names.has(cs, i), Sd.Names.has(ks, k), f, eu))

# the names xs that the object o of the def k comes from have the same Iface, when it is not
# dropped
def ifs.agree(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +k: List<&2, Word(8n)>, +s: Nt.Side, +o: Bui.Out, +eo: {Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == Some{o} : Maybe<&2, Bui.Out>}, +c: St.Out(Ag.Dropped(m, Op.run(h, n)), k),
  +u: St.Sub(xs, Bui.Out.names(o)), +q: St.Sub(xs, Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)))) ->
  K.Same(Bd.Iface, xs, Ag.Ifs(Op.run(h, n)), Eg.Ifaces.trie(Ag.Redone(m, Op.run(h, n)))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      -t2 = Bui.Out.names(o)
      +st = Op.run(h, n)
      -t1 = Eg.Entry.names(Ag.Entry.at(st, k))
      +r = Hi.users.ok(h, n, k, j, K1.p2.fst(St.In(t1, j), St.Sub(rest, t1), q))
      Tuple{Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(Ag.Redone(m, st))), Nm.Trie.get(Bd.Iface, j, Ag.Ifs(st)),
          If.redo.changed(Ag.Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Ag.Fd(m, st), Ag.Same(m, st), Mv.Move.sigs(m, st), Eg.Diff.sigs(Ag.Found(m, st)), Eg.Ifaces{Ag.Ifs(st), Nil{}}, j,
            iface.stays(Eg.Engine.is_wide(st), st, Ag.Marked(m, st), Ag.changed.Redone(m, st), k, s, o, j, eo, K1.p2.fst(St.In(t2, j), St.Sub(rest, t2), u), c,
              x => Us.all.here(Ag.changed.Redone(m, st), Eg.Engine.users(st), Eg.Picked.empty(), j, k, St.good.empty(), x, r)))),
        ifs.agree(rest, h, n, m, k, s, o, eo, c, K1.p2.snd(St.In(t2, j), St.Sub(rest, t2), u), K1.p2.snd(St.In(t1, j), St.Sub(rest, t1), q))}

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
      +t1 = Bd.Known.ifaces(kn)
      -t2: Bd.Known = Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), t1, Bd.Known.found(kn)}
      %Equal.sym(Bd.Known, kn, t2, known.eta(kn)) : {Some{Bui.Known.out(_, s, d0)} == Some{Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0)} : Maybe<&2, Bui.Out>}
      %{(-t2 = Bd.Scope.of(Bd.Def.names(d0), b); -t12 = Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), t1, Bd.Known.found(kn)}, s, d0); %fq : {t12 == Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, _}, s, d0) : Bui.Out}; %Cod.whole.same(Bd.Known.found(kn), d0, Bd.Known.sigs(kn), g, h) : {t12 == Bui.Out.of(Bd.Side.opt(s, Bd.Known.fuel(kn), Bd.Scope.infos(t2), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b)), _), Bd.Scope.names(t2)) : Bui.Out}; %{(%Equal.sym(List<&2, Word(8n)>, Bd.Def.name(d0), k, nm) : {Nm.Trie.get(Bd.Iface, _, t1) == Nm.Trie.get(Bd.Iface, _, b) : Maybe<&2, Bd.Iface>}; r : {Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), t1) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b) : Maybe<&2, Bd.Iface>}) : {Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), t1) == Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), b) : Maybe<&2, Bd.Iface>}} : {t12 == Bui.Out.of(Bd.Side.opt(s, Bd.Known.fuel(kn), Bd.Scope.infos(t2), Bd.Iface.info(_), Bd.Def.code(Bd.Known.found(kn), Bd.Known.sigs(kn), d0)), Bd.Scope.names(t2)) : Bui.Out}; %Sco.of.same(Bd.Def.names(d0), t1, b, (%Na.made.names(d0, kn, s, o, Equal.sym(Maybe<&2, Bui.Out>, Some{o}, Bui.Known.made(d, kn, s), e)) : K.Same(Bd.Iface, _, t1, b); i : K.Same(Bd.Iface, Na.Scoped(d0, kn), t1, b))) : {t12 == Bui.Out.of(Bd.Side.opt(s, Bd.Known.fuel(kn), Bd.Scope.infos(_), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d0), t1)), Bd.Def.code(Bd.Known.found(kn), Bd.Known.sigs(kn), d0)), Bd.Scope.names(_)) : Bui.Out}; {==}) : {Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), Bd.Known.sigs(kn), t1, Bd.Known.found(kn)}, s, d0) == Bui.Known.out(Bd.Known{Bd.Known.fuel(kn), g, b, gd}, s, d0) : Bui.Out}} : {Some{Bui.Known.out(t2, s, d0)} == Some{_} : Maybe<&2, Bui.Out>}
      {==}
    case None{}:
      {==}

# The names of an entry with a new object: those that the object uses
def sub.out(js: List<&2, List<&2, Word(8n)>>, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Bui.Out.names(o))) -> St.Sub(js, Eg.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      -t1 = Bui.Out.names(o)
      Tuple{Na.new.out(o, j, st, i, K1.p2.fst(St.In(t1, i), St.Sub(rest, t1), s)), sub.out(rest, o, j, st, K1.p2.snd(St.In(t1, i), St.Sub(rest, t1), s))}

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

def picked.in(+r: Eg.Picked, +g: St.Good(r), +k: List<&2, Word(8n)>, e: K1.Yes(Eg.Picked.has(r, k))) -> St.In(Eg.Picked.names(r), k):
  %St.picked.has(r, k, g) : {_ == True{} : Bool}
  e

# after the name of the def itself the names do not all fit
def own.not(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Eg.Picked) -> K1.No(Fit.is_all(Eg.Homes.fit(hs, k, r, Eg.Fit.own{}))):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{_, +j}, +rest}:
      {\{True: _ => own.not(rest, k, r); \{False: \{True: own.not(rest, k, r); \{False: {==}; \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> {Fit.is_all(Eg.Fit.with(b2, u => c2, Eg.Fit.own{}, f => Eg.Homes.fit(rest, k, r, f))) == False{} : Bool}}(Eg.Picked.has(r, j), Sd.Name.is_eq(j, k))
    case Con{Nt.Home.rt{}, +rest}:
      own.not(rest, k, r)

# they all fit, so each home has one of the names
def homes.all(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Eg.Picked, +g: St.Good(r), +e: K1.Yes(Fit.is_all(Eg.Homes.fit(hs, k, r, Eg.Fit.all{})))) -> Homed(hs, Eg.Picked.names(r)):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      -t1 = K1.P2(St.In(Eg.Picked.names(r), j), Homed(rest, Eg.Picked.names(r)))
      {\{True: _ => eb2 => e2 => Tuple{picked.in(r, g, j, eb2), homes.all(rest, k, r, g, e2)}; \{False: \{True: eb2 => e2 => K1.ft(t1, (%e2 : {_ == False{} : Bool}; own.not(rest, k, r))); \{False: eb2 => e2 => K1.ff(t1, e2); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @eb2: {Eg.Picked.has(r, j) == b2 : Bool} -> @e2: {Fit.is_all(Eg.Fit.with(b2, u => c2, Eg.Fit.all{}, f => Eg.Homes.fit(rest, k, r, f))) == True{} : Bool} -> t1}(Eg.Picked.has(r, j), Sd.Name.is_eq(j, k), {==}, e)
    case Con{Nt.Home.rt{}, +rest}:
      homes.all(rest, k, r, g, e)

# with the name of the def itself they do
def homes.mine(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +r: Eg.Picked, +g: St.Good(r), +f: Eg.Fit, +e: K1.No(Fit.is_no(Eg.Homes.fit(hs, k, r, f)))) -> Homed(hs, Eg.Picked.names(Eg.Picked.add(k, r))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +j}, +rest}:
      -t1 = Eg.Picked.names(Eg.Picked.add(k, r))
      {\{True: _ => eb2 => ec2 => e2 => Tuple{St.add.keep(k, r, j, picked.in(r, g, j, eb2)), homes.mine(rest, k, r, g, f, e2)}; \{False: \{True: eb2 => ec2 => e2 => Tuple{(%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, ec2)) : St.In(t1, _); St.add.here(k, r, g)), homes.mine(rest, k, r, g, Eg.Fit.own{}, e2)}; \{False: eb2 => ec2 => e2 => K1.ft(K1.P2(St.In(t1, j), Homed(rest, t1)), e2); \{}}}; \{}}} : @b2: Bool -> @c2: Bool -> @eb2: {Eg.Picked.has(r, j) == b2 : Bool} -> @ec2: {Sd.Name.is_eq(j, k) == c2 : Bool} -> @e2: {Fit.is_no(Eg.Fit.with(b2, u => c2, f, x2 => Eg.Homes.fit(rest, k, r, x2))) == False{} : Bool} -> K1.P2(St.In(t1, j), Homed(rest, t1))}(Eg.Picked.has(r, j), Sd.Name.is_eq(j, k), {==}, {==}, e)
    case Con{Nt.Home.rt{}, +rest}:
      homes.mine(rest, k, r, g, f, e)

# and those that an object uses that is there already
def sub.used(js: List<&2, List<&2, Word(8n)>>, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: St.Sub(js, Ag.used.at(st, j))) -> St.Sub(js, Eg.Picked.names(Hi.New(o, j, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+i, +rest}:
      -t1 = Ag.used.at(st, j)
      Tuple{Na.new.used(o, j, st, i, K1.p2.fst(St.In(t1, i), St.Sub(rest, t1), s)),
        sub.used(rest, o, j, st, K1.p2.snd(St.In(t1, i), St.Sub(rest, t1), s))}

def homed.used(hs: List<&2, Nt.Home>, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +s: Homed(hs, Ag.used.at(st, j))) -> Homed(hs, Eg.Picked.names(Hi.New(o, j, st))):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Nt.Home.def{_, +k}, +rest}:
      -t1 = Ag.used.at(st, j)
      Tuple{Na.new.used(o, j, st, k, K1.p2.fst(St.In(t1, k), Homed(rest, t1), s)),
        homed.used(rest, o, j, st, K1.p2.snd(St.In(t1, k), Homed(rest, t1), s))}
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
      +t9 = Hi.Fits(o, j, st)
      -t8 = Eg.Engine.keep(o, r, j, st)
      -t7 = Ag.used.at(st, j)
      -t6 = Hi.Made(st, s, j)
      +t5 = Ag.Entry.at(st, j)
      -t3 = Ag.Entry.at(t8, j)
      -t1 = Eg.Picked.names(Hi.New(o, j, st))
      %Np.name.eq(j, k, e) : Object.right(t8, _, s)
      %Equal.sym(Maybe<&2, Bui.Out>, Hi.Made(t8, s, j), t6, made.kept(o, r, j, st, j, s)) : Right(Eg.Entry.out(t3, s), _, Eg.Entry.names(t3))
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(t3), t1, Hi.kept.names(o, r, j, st)) : Right(Eg.Entry.out(t3, s), t6, _)
      %Equal.sym(Maybe<&2, Eg.Entry>, t3, Some{Hi.Kept(o, r, j, st)}, Hi.kept.here(o, r, j, st)) : Right(Eg.Entry.out(_, s), t6, t1)
      {\{Nt.Side.call: \{Nt.Side.call: \{None: p2 => q2 => p2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => p2; \{}}; \{}}}; \{Nt.Side.value: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.tree: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{}}}}; \{Nt.Side.value: \{Nt.Side.call: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.value: \{None: p2 => q2 => p2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => p2; \{}}; \{}}}; \{Nt.Side.tree: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{}}}}; \{Nt.Side.tree: \{Nt.Side.call: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.value: \{None: p2 => q2 => q2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => q2; \{}}; \{}}}; \{Nt.Side.tree: \{None: p2 => q2 => p2; \{Some: \{Eg.Entry: _ => _ => _ => _ => p2 => q2 => p2; \{}}; \{}}}; \{}}}}; \{}}}} : @r2: Nt.Side -> @s2: Nt.Side -> @e2: Maybe<&2, Eg.Entry> -> @p2: Right(Some{o}, Hi.Made(st, r2, j), t1) -> @q2: Right(Eg.Entry.out(e2, s2), Hi.Made(st, s2, j), t1) -> Right(Eg.Entry.out(Some{Eg.Entry.with(Maybe.default(&2, Eg.Entry, e2, Eg.Entry.empty(Nil{})), r2, o, t1)}, s2), Hi.Made(st, s2, j), t1)}(r, s, t5, Tuple{Equal.sym(Maybe<&2, Bui.Out>, Hi.Made(st, r, j), Some{o}, f), Tuple{sub.out(Bui.Out.names(o), o, j, st, St.sub.refl(Bui.Out.names(o))), {\{Eg.Fit.all: e22 => homes.all(Hi.Homes(o), j, Hi.From(o, j, st), Hi.from.good(o, j, st), (%e22 : {Fit.is_all(t9) == Fit.is_all(_) : Bool}; {==})); \{Eg.Fit.own: e22 => homes.mine(Hi.Homes(o), j, Hi.From(o, j, st), Hi.from.good(o, j, st), Eg.Fit.all{}, (%e22 : {Fit.is_no(t9) == Fit.is_no(_) : Bool}; {==})); \{Eg.Fit.no: e22 => homes.here(Hi.Homes(o), Hi.From(o, j, st), Hi.from.good(o, j, st)); \{}}}} : @f2: Eg.Fit -> @e22: {t9 == f2 : Eg.Fit} -> Homed(Hi.Homes(o), Eg.Picked.names(Hi.New.if(f2, o, j, st)))}(t9, {==})}}, {\{None: ex2 => t2 => Unit{}; \{Some: +a => ex2 => (+t4 = Ob.Obj.homes(Bui.Out.obj(a), Nil{}); \{Tuple: e3 => u => (+v = {(%used.names(t5, s, a, ex2) : Uses(a, _); u) : Uses(a, t7)}; Tuple{e3, Tuple{sub.used(Bui.Out.names(a), o, j, st, K1.p2.fst(St.Sub(Bui.Out.names(a), t7), Homed(t4, t7), v)), homed.used(t4, o, j, st, K1.p2.snd(St.Sub(Bui.Out.names(a), t7), Homed(t4, t7), v))}}); \{}}); \{}}} : @x2: Maybe<&2, Bui.Out> -> @+ex2: {Eg.Entry.out(t5, s) == x2 : Maybe<&2, Bui.Out>} -> @t2: Right(x2, t6, Eg.Entry.names(t5)) -> Right(x2, t6, t1)}(Eg.Entry.out(t5, s), {==}, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : Object.right(st, _, s); ih : Object.right(st, j, s))))
    case False{}:
      -t10 = Ag.Entry.at(Eg.Engine.keep(o, r, j, st), k)
      %Equal.sym(Maybe<&2, Bui.Out>, Hi.Made(Eg.Engine.keep(o, r, j, st), s, k), Hi.Made(st, s, k), made.kept(o, r, j, st, k, s)) : Right(Eg.Entry.out(t10, s), _, Eg.Entry.names(t10))
      %Equal.sym(Maybe<&2, Eg.Entry>, t10, Ag.Entry.at(st, k), Hi.kept.other(o, r, j, st, k, e)) : Right(Eg.Entry.out(_, s), Hi.Made(st, s, k), Eg.Entry.names(_))
      ih

# FACT: each object is the one that a fresh compile of these defs would make
def objects.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +s: Nt.Side) -> Object.right(Op.run(h, n), k, s):
  match h:
    case Nil{}:
      Unit{}
    case Con{Op.Op.move{+m}, +rest}:
      +t3 = Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, Op.run(rest, n)), Eg.Engine.entries(Op.run(rest, n))))
      +t1 = Op.run(rest, n)
      +t14 = Eg.Engine.entries(t1)
      +t13 = Ag.Again(m, t1)
      -t12 = Hi.Made(t1, s, k)
      +t11 = Ag.Dropped(m, t1)
      +t7 = Ag.Def.at(t1, k)
      +t6 = Ag.Entry.at(t1, k)
      -t10 = Eg.Entry.names(t6)
      +t4 = Eg.Picked.names(En.Renewed(Mv.Move.defs(m, t1), k, t3))
      +t2 = Mv.Move.run(m, t1)
      -t9 = Ag.Entry.at(t2, k)
      +t8 = Eg.Engine.known(t2)
      -t5 = Hi.Made(t2, s, k)
      By.bool.of(Sd.Names.has(t13, k), b => Object.right(t2, k, s), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, t9, Eg.Entry.bare(t4), En.renew.in(t13, Mv.Move.defs(m, t1), Eg.Entries.drop(t11, t14), k, e3, Ag.again.once(m, t1))) : Right(Eg.Entry.out(_, s), t5, Eg.Entry.names(t9)); %Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(Eg.Entry.bare(t4), s), None{}, En.bare.out(t4, s)) : Right(_, t5, Eg.Entry.names(t9)); Unit{}), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, t9, t3, Hi.entry.stays(m, t1, k, e3)) : Right(Eg.Entry.out(_, s), t5, Eg.Entry.names(_)); By.bool.of(Sd.Names.has(t11, k), c => Right(Eg.Entry.out(t3, s), t5, Eg.Entry.names(t3)), +e2 => (%Equal.sym(Maybe<&2, Bui.Out>, Eg.Entry.out(t3, s), None{}, En.drop.in(t11, t14, k, s, e2)) : Right(_, t5, Eg.Entry.names(t3)); Unit{}), +e2 => (%Equal.sym(Maybe<&2, Eg.Entry>, t3, t6, En.drop.out(t11, t14, k, e2)) : Right(Eg.Entry.out(_, s), t5, Eg.Entry.names(_)); {\{Some: +o3 => ex2 => \{Tuple: +e4 => +u => Tuple{Equal.trans(Maybe<&2, Bui.Out>, Some{o3}, t12, t5, e4, (%Ag.def.stays(m, t1, k, Bo.not.in(Sd.Names.has(Df.Ds(Ag.Found(m, t1)), k), Sd.Names.has(t13, k), x => Ag.again.def(m, t1, k, x), e3)) : {t12 == Bui.Known.made(_, t8, s) : Maybe<&2, Bui.Out>}; Ag.fd.or.none(m, t1, k, {t12 == Bui.Known.made(t7, t8, s) : Maybe<&2, Bui.Out>}, e3, fq => made.local(t7, k, Hi.named.ok(rest, n, k), Eg.Engine.known(t1), Mv.Move.sigs(m, t1), Eg.Ifaces.trie(Ag.Redone(m, t1)), Bd.Known.found(t8), s, o3, e4, sigs.agree(Eg.Def.names(t7), rest, n, m, k, e3, St.sub.refl(Eg.Def.names(t7))), ifs.agree(Bui.Out.names(o3), rest, n, m, k, s, o3, ex2, e2, St.sub.refl(Bui.Out.names(o3)), K1.p2.fst(St.Sub(Bui.Out.names(o3), t10), Homed(Ob.Obj.homes(Bui.Out.obj(o3), Nil{}), t10), u)), Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Eg.Ifaces.trie(Ag.Redone(m, t1))), Nm.Trie.get(Bd.Iface, k, Ag.Ifs(t1)), If.redo.out(t13, Eg.Engine.defs(t1), Mv.Move.defs(m, t1), Ag.Fd(m, t1), Ag.Same(m, t1), Mv.Move.sigs(m, t1), Eg.Diff.sigs(Ag.Found(m, t1)), Eg.Ifaces{Ag.Ifs(t1), Nil{}}, k, e3)), fq), nz => (%Equal.sym(Maybe<&2, Bk.Def>, t7, None{}, nz) : {Bui.Known.made(_, Eg.Engine.known(t1), s) == Bui.Known.made(_, t8, s) : Maybe<&2, Bui.Out>}; {==})))), u}; \{}}; \{None: ex2 => r2 => Unit{}; \{}}} : @x2: Maybe<&2, Bui.Out> -> @ex2: {Eg.Entry.out(t6, s) == x2 : Maybe<&2, Bui.Out>} -> @r2: Right(x2, t12, t10) -> Right(x2, t5, t10)}(Eg.Entry.out(t6, s), {==}, objects.ok(rest, n, k, s))))))
    case Con{Op.Op.made{+r, +j}, +rest}:
      +ih = objects.ok(rest, n, k, s)
      Hi.made.case(st => Object.right(st, k, s), r, j, Op.run(rest, n), ih, o => f => e => object.keep(Sd.Name.is_eq(j, k), o, r, j, Op.run(rest, n), k, s, {==}, f, ih))
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => Right(Eg.Entry.out(Nm.Trie.get(Eg.Entry, k, es), s), Bui.Known.made(Nm.Trie.get(Bk.Def, k, ds), kn, s), Te.names.get(k, es)), Op.run(rest, n), pl, la, objects.ok(rest, n, k, s))
