# The engine: a move that leaves the defs of a group as they are
# ==============================================================
#
# ks are the names of a group that names no other defs (group.bend). When a move changes none
# of its defs, the engine keeps their entries, with all objects (entry.stays).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./picks.bend as Pk
import ./moves.bend as Mv
import ./diff.bend as Df
import ./entries.bend as En
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_names.bend as Na
import ./tab_objects.bend as Oj
import ./group.bend as Gr
import ./group_same.bend as Gs
import ./group_users.bend as Gu
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

# Defs that stay
# --------------

# the defs js are in ds what they are in es
def Stay(js: Names(), +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      K.P2({Nm.Trie.get(Bk.Def, j, ds) == Nm.Trie.get(Bk.Def, j, es) : Maybe<&2, Bk.Def>}, Stay(rest, es, ds))

def found.free(+m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +u: {Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, st)) == Ag.Def.at(st, k) : Maybe<&2, Bk.Def>}) -> Gs.Free(Ag.Found(m, st), k):
  Gs.of.free(Mv.Move.names(m, st), Eg.Engine.defs(st), Ag.Sigs(st), Mv.Move.defs(m, st), Mv.Move.sigs(m, st), Ag.Diff0(), k, u, Tuple{{==}, {==}})

# they are not found to differ
def defs.far(js: Names(), +m: Mv.Move, +st: Eg.Engine, u: Stay(js, Eg.Engine.defs(st), Mv.Move.defs(m, st))) -> Gr.Far(js, Df.Ds(Ag.Found(m, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = u
      Tuple{K.p2.fst(St.Out(Df.Ds(Ag.Found(m, st)), j), St.Out(Df.Ss(Ag.Found(m, st)), j), found.free(m, st, j, a)), defs.far(rest, m, st, r)}

# nor are their signatures
def sigs.far(js: Names(), +m: Mv.Move, +st: Eg.Engine, u: Stay(js, Eg.Engine.defs(st), Mv.Move.defs(m, st))) -> Gr.Far(js, Df.Ss(Ag.Found(m, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = u
      Tuple{K.p2.snd(St.Out(Df.Ds(Ag.Found(m, st)), j), St.Out(Df.Ss(Ag.Found(m, st)), j), found.free(m, st, j, a)), sigs.far(rest, m, st, r)}

def again.far(js: Names(), +m: Mv.Move, +st: Eg.Engine, +ks: Names(), +c: Gr.Closed(ks, ks, Eg.Engine.defs(st)), +fd: Gr.Far(ks, Df.Ds(Ag.Found(m, st))), +fs: Gr.Far(ks, Df.Ss(Ag.Found(m, st))), +sq: {Ag.Same(m, st) == True{} : Bool}, s: St.Sub(js, ks)) -> Gr.Far(js, Ag.Again(m, st)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = s
      Tuple{Ag.same.again(m, st, j, sq, Pk.looks.miss(Eg.Picked.names(Eg.Users.all(Df.Ds(Ag.Found(m, st)), Eg.Engine.lookers(st), Eg.Picked.empty())), Eg.Diff.defs(Ag.Found(m, st)), Eg.Engine.defs(st), Ag.Inner(m, st), j, Gr.misses.far(Eg.Prims.names(Eg.Engine.defs(st), j), Eg.Diff.defs(Ag.Found(m, st)), ks, Ag.defs.good(m, st), Gr.prims.sub(Eg.Engine.defs(st), j, ks, c, a), fd), Pk.calls.miss(Eg.Picked.names(Eg.Users.all(Df.Ss(Ag.Found(m, st)), Eg.Engine.users(st), Eg.Picked.empty())), Eg.Diff.sigs(Ag.Found(m, st)), Eg.Engine.defs(st), Eg.Diff.defs(Ag.Found(m, st)), j, Gr.misses.far(Eg.Def.names(Ag.Def.at(st, j)), Eg.Diff.sigs(Ag.Found(m, st)), ks, Ag.sigs.good(m, st), Gr.closed.at(ks, ks, Eg.Engine.defs(st), j, c, a), fs), Gr.far.at(ks, Df.Ds(Ag.Found(m, st)), j, fd, a)))), again.far(rest, m, st, ks, c, fd, fs, sq, r)}

# a name that is not done again does not change
def redo.other(js: Names(), +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Eg.Picked, +r: Eg.Ifaces, +k: List<&2, Word(8n)>, +n: St.Out(js, k), o: St.Out(Eg.Ifaces.changed(r), k)) -> St.Out(Eg.Ifaces.changed(Eg.Ifaces.redo(js, es, ds, fd, same, sg, ss, r)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      +d = Nm.Trie.get(Bk.Def, j, ds)
      +e = Nm.Trie.get(Bk.Def, j, es)
      +i = Eg.Iface.of(d, fd, sg, ds)
      redo.other(rest, es, ds, fd, same, sg, ss, Eg.Ifaces.step(j, i, e, d, ss, same, r), k, St.or.no.r(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), n),
        {\{True: \{Eg.Ifaces: _ => _ => o2 => o2; \{}}; \{False: \{Eg.Ifaces: _ => +cs => o2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, St.or.no.l(Sd.Name.is_eq(j, k), Eg.Names.has(rest, k), n)) : {Bool.or(_, Eg.Names.has(cs, k)) == False{} : Bool}; o2); \{}}; \{}}} : @b2: Bool -> @r2: Eg.Ifaces -> @o2: St.Out(Eg.Ifaces.changed(r2), k) -> St.Out(Eg.Ifaces.changed(Eg.Ifaces.if(b2, j, i, r2)), k)}(Eg.Iface.same(Nm.Trie.get(Bd.Iface, j, Eg.Ifaces.trie(r)), i, u => Bool.and(same, Eg.Small.same(e, d, ss))), r, o))

def changed.far(js: Names(), +m: Mv.Move, +st: Eg.Engine, f: Gr.Far(js, Ag.Again(m, st))) -> Gr.Far(js, Eg.Ifaces.changed(Ag.Redone(m, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = f
      Tuple{redo.other(Ag.Again(m, st), Eg.Engine.defs(st), Mv.Move.defs(m, st), Ag.Fd(m, st), Ag.Same(m, st), Mv.Move.sigs(m, st), Eg.Diff.sigs(Ag.Found(m, st)), Eg.Ifaces{Ag.Ifs(st), Nil{}}, j, a, {==}), changed.far(rest, m, st, r)}

# what the engine says of the defs of the group has names of the group
def known.all(js: Names(), +ks: Names(), +h: Op.Ops(), +n: Op.Seed, c: Gr.Closed(js, ks, Eg.Engine.defs(Op.run(h, n)))) -> Gr.Known(js, ks, Ag.Ifs(Op.run(h, n))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      Tuple{(%Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Ag.Ifs(Op.run(h, n))), Eg.Iface.of(Ag.Def.at(Op.run(h, n), j), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Oj.ifs.ok(h, n, j)) : St.Sub(Gr.Iface.names(_), ks);
          Gr.iface.names(Ag.Def.at(Op.run(h, n), j), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n)), ks, a)), known.all(rest, ks, h, n, r)}

# FACT: an object of the group comes from names of the group
def object.sub(+h: Op.Ops(), +n: Op.Seed, +ks: Names(), +c: Gr.Closed(ks, ks, Eg.Engine.defs(Op.run(h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Bui.Out, e: {Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == Some{o} : Maybe<&2, Bui.Out>}) -> St.Sub(Bui.Out.names(o), ks):
  {\{None: e3 => r2 => Kt.none.some(Bui.Out, St.Sub(Bui.Out.names(o), ks), o, e3); \{Some: +a => e3 => \{Tuple: f => _ => (%Kt.some.inj(Bui.Out, a, o, e3) : St.Sub(Bui.Out.names(_), ks); By.maybe(Bk.Def, Ag.Def.at(Op.run(h, n), k), d => @u: St.Sub(Eg.Def.names(d), ks) -> @e2: {Some{a} == Bui.Known.made(d, Eg.Engine.known(Op.run(h, n)), s) : Maybe<&2, Bui.Out>} -> St.Sub(Bui.Out.names(a), ks), u => e2 => Kt.none.some(Bui.Out, St.Sub(Bui.Out.names(a), ks), a, Equal.sym(Maybe<&2, Bui.Out>, Some{a}, None{}, e2)), +d0 => u => e2 => (%Equal.sym(Names(), Bui.Out.names(a), Na.Scoped(d0, Eg.Engine.known(Op.run(h, n))), Na.made.names(d0, Eg.Engine.known(Op.run(h, n)), s, a, Equal.sym(Maybe<&2, Bui.Out>, Some{a}, Bui.Known.made(Some{d0}, Eg.Engine.known(Op.run(h, n)), s), e2))) : St.Sub(_, ks); Gr.scoped.sub(Bd.Def.names(d0), Bd.Known.ifaces(Eg.Engine.known(Op.run(h, n))), ks, known.all(ks, ks, h, n, c), u)))(Gr.closed.at(ks, ks, Eg.Engine.defs(Op.run(h, n)), k, c, i))(f)); \{}}; \{}}} : @x2: Maybe<&2, Bui.Out> -> @e3: {x2 == Some{o} : Maybe<&2, Bui.Out>} -> @r2: Oj.Right(x2, Hi.Made(Op.run(h, n), s, k), Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k))) -> St.Sub(Bui.Out.names(o), ks)}(Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s), e, Oj.objects.ok(h, n, k, s))

# Drops
# -----

# a user k of one of the names js
def User(+js: Names(), +us: Nm.Trie<Names()>, +k: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, x => K.P2(St.In(js, x), {Us.Reg(us, x, k) == True{} : Bool})>

# FACT: each of all users is a user of one of the names
def all.inv(js: Names(), +us: Nm.Trie<Names()>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k)) -> Either<&2, &2, St.In(Eg.Picked.names(s), k), User(js, us, k)>:
  match js:
    case Nil{}:
      Inl{h}
    case Con{+j, +rest}:
      {\{Inl: a => By.bool.of(Eg.Names.has(Eg.Users.get(us, j), k), b => @h2: {Bool.or(b, Eg.Names.has(Eg.Picked.names(s), k)) == True{} : Bool} -> Either<&2, &2, St.In(Eg.Picked.names(s), k), User(Con{j, rest}, us, k)>, +e => h2 => Inr{(j, (St.in.here(j, rest), e))}, +e => h2 => Inl{h2})(St.adds.inv(Eg.Users.get(us, j), s, k, a)); \{Inr: \{Tuple: +x => \{Tuple: a => c => Inr{(x, (St.in.there(j, rest, x, a), c))}; \{}}; \{}}; \{}}} : @h3: Either<&2, &2, St.In(Eg.Picked.names(Eg.Picked.adds(Eg.Users.get(us, j), s)), k), User(rest, us, k)> -> Either<&2, &2, St.In(Eg.Picked.names(s), k), User(Con{j, rest}, us, k)>}(all.inv(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), k, h))

# the group, one of its defs, and an object of it
def has.sub(c: Maybe<&2, Bui.Out>, +h: Op.Ops(), +n: Op.Seed, +ks: Names(), +cl: Gr.Closed(ks, ks, Eg.Engine.defs(Op.run(h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +x: List<&2, Word(8n)>, e: {Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == c : Maybe<&2, Bui.Out>}, y: {Gu.Has(c, x) == True{} : Bool}) -> St.In(ks, x):
  match c:
    case Some{+o}:
      Gr.sub.at(Bui.Out.names(o), ks, x, object.sub(h, n, ks, cl, k, i, s, o, e), y)
    case None{}:
      K.ff(St.In(ks, x), y)

def out.miss(c: Maybe<&2, Bui.Out>, +h: Op.Ops(), +n: Op.Seed, +ks: Names(), +cl: Gr.Closed(ks, ks, Eg.Engine.defs(Op.run(h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +cs: Eg.Picked, +g: St.Good(cs), +f: Gr.Far(ks, Eg.Picked.names(cs)), e: {Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == c : Maybe<&2, Bui.Out>}) -> {Eg.Out.hit(c, cs) == False{} : Bool}:
  match c:
    case Some{+o}:
      %Equal.sym(Bool, Eg.Picked.misses(Bui.Out.names(o), cs), True{}, Gr.misses.far(Bui.Out.names(o), cs, ks, g, object.sub(h, n, ks, cl, k, i, s, o, e), f)) : {Bool.not(_) == False{} : Bool}
      {==}
    case None{}:
      {==}

def or.no(a: Bool, b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case False{}:
      g
    case True{}:
      h

# no object of the def k comes from a name of cs
def entry.miss(e: Maybe<&2, Eg.Entry>, +h: Op.Ops(), +n: Op.Seed, +ks: Names(), +cl: Gr.Closed(ks, ks, Eg.Engine.defs(Op.run(h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +cs: Eg.Picked, +g: St.Good(cs), +f: Gr.Far(ks, Eg.Picked.names(cs)), +ee: {Ag.Entry.at(Op.run(h, n), k) == e : Maybe<&2, Eg.Entry>}) -> {Eg.Entry.hit(e, cs) == False{} : Bool}:
  match e:
    case None{}:
      {==}
    case Some{Eg.Entry{+js, +c, +v, +t}}:
      +en = {e : Maybe<&2, Eg.Entry>}
      or.no(Bool.or(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs)), Eg.Out.hit(t, cs),
        or.no(Eg.Out.hit(c, cs), Eg.Out.hit(v, cs),
          out.miss(c, h, n, ks, cl, k, i, Nt.Side.call{}, cs, g, f, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Op.run(h, n), k), en, ee) : {Eg.Entry.out(_, Nt.Side.call{}) == c : Maybe<&2, Bui.Out>}; {==})),
          out.miss(v, h, n, ks, cl, k, i, Nt.Side.value{}, cs, g, f, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Op.run(h, n), k), en, ee) : {Eg.Entry.out(_, Nt.Side.value{}) == v : Maybe<&2, Bui.Out>}; {==}))),
        out.miss(t, h, n, ks, cl, k, i, Nt.Side.tree{}, cs, g, f, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Op.run(h, n), k), en, ee) : {Eg.Entry.out(_, Nt.Side.tree{}) == t : Maybe<&2, Bui.Out>}; {==})))

def far.of(js: Names(), +cs: Names(), f: Gr.Far(js, cs)) -> Gr.Far(js, Eg.Picked.names(Eg.Picked.of(cs))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, r) = f
      Tuple{Ag.not.in(Eg.Names.has(Eg.Picked.names(Eg.Picked.of(cs)), j), Eg.Names.has(cs, j), x => St.of.inv(cs, j, x), a), far.of(rest, cs, r)}

# FACT: a move that leaves the defs of the group as they are, and what our solver says, keeps an
# entry of the group that has an object
def entry.stays(+h: Op.Ops(), +n: Op.Seed, +m: Mv.Move, +ks: Names(), +cl: Gr.Closed(ks, ks, Eg.Engine.defs(Op.run(h, n))), +u: Stay(ks, Eg.Engine.defs(Op.run(h, n)), Mv.Move.defs(m, Op.run(h, n))), +sq: {Ag.Same(m, Op.run(h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Bui.Out, +eo: {Eg.Entry.out(Ag.Entry.at(Op.run(h, n), k), s) == Some{o} : Maybe<&2, Bui.Out>}) ->
  {Ag.Entry.at(Mv.Move.run(m, Op.run(h, n)), k) == Ag.Entry.at(Op.run(h, n), k) : Maybe<&2, Eg.Entry>}:
  +st = Op.run(h, n)
  +fa = {again.far(ks, m, st, ks, cl, defs.far(ks, m, st, u), sigs.far(ks, m, st, u), sq, St.sub.refl(ks)) : Gr.Far(ks, Ag.Again(m, st))}
  Equal.trans(Maybe<&2, Eg.Entry>, Ag.Entry.at(Mv.Move.run(m, st), k), Nm.Trie.get(Eg.Entry, k, Eg.Entries.drop(Ag.Dropped(m, st), Eg.Engine.entries(st))), Ag.Entry.at(st, k),
    Hi.entry.stays(m, st, k, Gr.far.at(ks, Ag.Again(m, st), k, fa, i)),
    En.drop.out(Ag.Dropped(m, st), Eg.Engine.entries(st), k, By.bool(Eg.Engine.is_wide(st), wide => @w: {Eg.Engine.is_wide(Op.run(h, n)) == wide : Bool} -> St.Out(Eg.Names.dropped(wide, Eg.Picked.names(Eg.Users.all(Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty())), Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.entries(Op.run(h, n))), k), w => Pk.hit.miss(Eg.Picked.names(Eg.Users.all(Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty())), Eg.Picked.of(Eg.Ifaces.changed(Ag.Redone(m, st))), Eg.Engine.entries(Op.run(h, n)), k, entry.miss(Ag.Entry.at(Op.run(h, n), k), h, n, ks, cl, k, i, Eg.Picked.of(Eg.Ifaces.changed(Ag.Redone(m, st))), St.of.good(Eg.Ifaces.changed(Ag.Redone(m, st))), far.of(ks, Eg.Ifaces.changed(Ag.Redone(m, st)), changed.far(ks, m, st, fa)), {==})), w => By.bool.of(Eg.Names.has(Eg.Picked.names(Eg.Users.all(Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty())), k), b => {b == False{} : Bool}, e => {\{Inl: a => K.ff({True{} == False{} : Bool}, a); \{Inr: \{Tuple: +x => \{Tuple: a => b3 => (+st2 = Op.run(h, n); +e3 = {(%Oj.used.names(Ag.Entry.at(st2, k), s, o, eo) : St.In(_, x); Gu.exact.ok(h, n, k, x, b3)) : St.In(Eg.Entry.used(Ag.Entry.at(st2, k)), x)}; Df.no.both({True{} == False{} : Bool}, Eg.Names.has(Eg.Ifaces.changed(Ag.Redone(m, st)), x), a, Gr.far.at(ks, Eg.Ifaces.changed(Ag.Redone(m, st)), x, changed.far(ks, m, st, fa), By.bool.of(Sd.Name.is_eq(k, x), b2 => St.In(ks, x), eb => (%Np.name.eq(k, x, eb) : St.In(ks, _); i), eb => {\{None: +ee2 => y3 => K.ff(St.In(ks, x), y3); \{Some: \{Eg.Entry: +js => +c => +v => +t => +ee2 => y3 => (+en = {Some{Eg.Entry{js, c, v, t}} : Maybe<&2, Eg.Entry>}; {\{True: _ => h2 => x2 => y2 => x2({==}); \{False: \{True: h2 => x2 => y2 => y2({==}); \{False: h2 => x2 => y2 => has.sub(t, h, n, ks, cl, k, i, Nt.Side.tree{}, x, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Op.run(h, n), k), en, ee2) : {Eg.Entry.out(_, Nt.Side.tree{}) == t : Maybe<&2, Bui.Out>}; {==}), h2); \{}}}; \{}}} : @a2: Bool -> @b22: Bool -> @h2: {Bool.or(a2, Bool.or(b22, Gu.Has(t, x))) == True{} : Bool} -> @x2: ({a2 == True{} : Bool} -> St.In(ks, x)) -> @y2: ({b22 == True{} : Bool} -> St.In(ks, x)) -> St.In(ks, x)}(Gu.Has(c, x), Gu.Has(v, x), y3, a3 => has.sub(c, h, n, ks, cl, k, i, Nt.Side.call{}, x, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Op.run(h, n), k), en, ee2) : {Eg.Entry.out(_, Nt.Side.call{}) == c : Maybe<&2, Bui.Out>}; {==}), a3), a3 => has.sub(v, h, n, ks, cl, k, i, Nt.Side.value{}, x, (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Op.run(h, n), k), en, ee2) : {Eg.Entry.out(_, Nt.Side.value{}) == v : Maybe<&2, Bui.Out>}; {==}), a3))); \{}}; \{}}} : @e2: Maybe<&2, Eg.Entry> -> @+ee2: {Ag.Entry.at(Op.run(h, n), k) == e2 : Maybe<&2, Eg.Entry>} -> @y3: {Gu.Comes(e2, x) == True{} : Bool} -> St.In(ks, x)}(Ag.Entry.at(Op.run(h, n), k), {==}, Gu.narrow.ok(h, n, k, x, eb, w, e3)))))); \{}}; \{}}; \{}}} : @u2: Either<&2, &2, St.In(Nil{}, k), User(Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(Op.run(h, n)), k)> -> {True{} == False{} : Bool}}(all.inv(Eg.Ifaces.changed(Ag.Redone(m, st)), Eg.Engine.users(Op.run(h, n)), Eg.Picked.empty(), k, e)), e => {==}))({==})))
