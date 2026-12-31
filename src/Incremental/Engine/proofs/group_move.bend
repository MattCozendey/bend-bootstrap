# The engine: a move that leaves the defs of a group as they are
# ==============================================================
#
# ks are the names of a group that names no other defs (group.bend). When a move changes none
# of its defs, the engine keeps their entries, with all objects (entry.stays).

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Kt
import ../core.bend as Co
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
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/shared.bend as Cfg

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

def found.free(-R: Data, -O: Data, -L: Data, +m: Mv.Move, +st: Co.Engine<R, O, L>, +k: List<&2, Word(8n)>, +u: {Nm.Trie.get(Bk.Def, k, Mv.Move.defs(R, O, L, m, st)) == Ag.Def.at(R, O, L, st, k) : Maybe<&2, Bk.Def>}) -> Gs.Free(Ag.Found(R, O, L, m, st), k):
  Gs.of.free(Mv.Move.names(R, O, L, m, st), Co.Engine.defs(R, O, L, st), Ag.Sigs(R, O, L, st), Mv.Move.defs(R, O, L, m, st), Mv.Move.sigs(R, O, L, m, st), Ag.Diff0(), k, u, Tuple{{==}, {==}})

# they are not found to differ
def defs.far(-R: Data, -O: Data, -L: Data, js: Names(), +m: Mv.Move, +st: Co.Engine<R, O, L>, u: Stay(js, Co.Engine.defs(R, O, L, st), Mv.Move.defs(R, O, L, m, st))) -> Gr.Far(js, Df.Ds(Ag.Found(R, O, L, m, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = u
      Tuple{K.p2.fst(St.Out(Df.Ds(Ag.Found(R, O, L, m, st)), j), St.Out(Df.Ss(Ag.Found(R, O, L, m, st)), j), found.free(R, O, L, m, st, j, a)), defs.far(R, O, L, rest, m, st, r)}

# nor are their signatures
def sigs.far(-R: Data, -O: Data, -L: Data, js: Names(), +m: Mv.Move, +st: Co.Engine<R, O, L>, u: Stay(js, Co.Engine.defs(R, O, L, st), Mv.Move.defs(R, O, L, m, st))) -> Gr.Far(js, Df.Ss(Ag.Found(R, O, L, m, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = u
      Tuple{K.p2.snd(St.Out(Df.Ds(Ag.Found(R, O, L, m, st)), j), St.Out(Df.Ss(Ag.Found(R, O, L, m, st)), j), found.free(R, O, L, m, st, j, a)), sigs.far(R, O, L, rest, m, st, r)}

# so the edit does none of them again
def inside.out(-R: Data, -O: Data, -L: Data, +m: Mv.Move, +st: Co.Engine<R, O, L>, +ks: Names(), +c: Gr.Closed(ks, ks, Co.Engine.defs(R, O, L, st)), +fd: Gr.Far(ks, Df.Ds(Ag.Found(R, O, L, m, st))), +fs: Gr.Far(ks, Df.Ss(Ag.Found(R, O, L, m, st))), +k: List<&2, Word(8n)>, +i: St.In(ks, k)) -> St.Out(Ag.Inside(R, O, L, m, st), k):
  Pk.looks.miss(Co.Picked.names(Co.Lookers.all(Df.Ds(Ag.Found(R, O, L, m, st)), Co.Engine.lookers(R, O, L, st), Co.Picked.empty())), Co.Diff.defs(Ag.Found(R, O, L, m, st)), Co.Engine.defs(R, O, L, st), Ag.Inner(R, O, L, m, st), k, Gr.misses.far(Co.Prims.names(Co.Engine.defs(R, O, L, st), k), Co.Diff.defs(Ag.Found(R, O, L, m, st)), ks, Ag.defs.good(R, O, L, m, st), Gr.prims.sub(Co.Engine.defs(R, O, L, st), k, ks, c, i), fd), Pk.calls.miss(Co.Picked.names(Co.Users.all(Df.Ss(Ag.Found(R, O, L, m, st)), Co.Engine.users(R, O, L, st), Co.Picked.empty())), Co.Diff.sigs(Ag.Found(R, O, L, m, st)), Co.Engine.defs(R, O, L, st), Co.Diff.defs(Ag.Found(R, O, L, m, st)), k, Gr.misses.far(Co.Def.names(Ag.Def.at(R, O, L, st, k)), Co.Diff.sigs(Ag.Found(R, O, L, m, st)), ks, Ag.sigs.good(R, O, L, m, st), Gr.closed.at(ks, ks, Co.Engine.defs(R, O, L, st), k, c, i), fs), Gr.far.at(ks, Df.Ds(Ag.Found(R, O, L, m, st)), k, fd, i)))

# nor does the move, when our solver says what it said
def again.out(-R: Data, -O: Data, -L: Data, +m: Mv.Move, +st: Co.Engine<R, O, L>, +ks: Names(), +c: Gr.Closed(ks, ks, Co.Engine.defs(R, O, L, st)), +fd: Gr.Far(ks, Df.Ds(Ag.Found(R, O, L, m, st))), +fs: Gr.Far(ks, Df.Ss(Ag.Found(R, O, L, m, st))), +sq: {Ag.Same(R, O, L, m, st) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k)) -> St.Out(Ag.Again(R, O, L, m, st), k):
  Ag.same.again(R, O, L, m, st, k, sq, inside.out(R, O, L, m, st, ks, c, fd, fs, k, i))

def again.far(-R: Data, -O: Data, -L: Data, js: Names(), +m: Mv.Move, +st: Co.Engine<R, O, L>, +ks: Names(), +c: Gr.Closed(ks, ks, Co.Engine.defs(R, O, L, st)), +fd: Gr.Far(ks, Df.Ds(Ag.Found(R, O, L, m, st))), +fs: Gr.Far(ks, Df.Ss(Ag.Found(R, O, L, m, st))), +sq: {Ag.Same(R, O, L, m, st) == True{} : Bool}, s: St.Sub(js, ks)) -> Gr.Far(js, Ag.Again(R, O, L, m, st)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = s
      Tuple{again.out(R, O, L, m, st, ks, c, fd, fs, sq, j, a), again.far(R, O, L, rest, m, st, ks, c, fd, fs, sq, r)}

# Interfaces
# ----------

def if.other(b: Bool, +j: List<&2, Word(8n)>, +i: Maybe<&2, Bd.Iface>, r: Co.Ifaces, +k: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, k) == False{} : Bool}, o: St.Out(Co.Ifaces.changed(r), k)) -> St.Out(Co.Ifaces.changed(Co.Ifaces.if(b, j, i, r)), k):
  match b r:
    case True{} Co.Ifaces{_, _}:
      o
    case False{} Co.Ifaces{_, +cs}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, n) : {Bool.or(_, Co.Names.has(cs, k)) == False{} : Bool}
      o

# a name that is not done again does not change
def redo.other(~lim: Cfg.Limits, js: Names(), +es: Nm.Trie<Bk.Def>, +ds: Nm.Trie<Bk.Def>, +fd: Bool, +same: Bool, +sg: Nm.Trie<Nv.Sig>, +ss: Co.Picked, +r: Co.Ifaces, +k: List<&2, Word(8n)>, +n: St.Out(js, k), o: St.Out(Co.Ifaces.changed(r), k)) -> St.Out(Co.Ifaces.changed(Co.Ifaces.redo(~lim, js, es, ds, fd, same, sg, ss, r)), k):
  match js:
    case Nil{}:
      o
    case Con{+j, +rest}:
      +d = Nm.Trie.get(Bk.Def, j, ds)
      +e = Nm.Trie.get(Bk.Def, j, es)
      +i = Co.Iface.of(~lim, d, fd, sg, ds)
      redo.other(~lim, rest, es, ds, fd, same, sg, ss, Co.Ifaces.step(j, i, e, d, ss, same, r), k, Bo.or.f.r(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), n), if.other(Co.Iface.same(Nm.Trie.get(Bd.Iface, j, Co.Ifaces.trie(r)), i, u => Bool.and(same, Co.Small.same(e, d, ss))), j, i, r, k, Bo.or.f.l(Sd.Name.is_eq(j, k), Co.Names.has(rest, k), n), o))

def changed.far(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, js: Names(), +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, f: Gr.Far(js, Ag.Again(TR, TO, TL, m, st))) -> Gr.Far(js, Co.Ifaces.changed(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, st))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (+a, r) = f
      Tuple{redo.other(~lim, Ag.Again(TR, TO, TL, m, st), Co.Engine.defs(TR, TO, TL, st), Mv.Move.defs(TR, TO, TL, m, st), Ag.Fd(TR, TO, TL, m, st), Ag.Same(TR, TO, TL, m, st), Mv.Move.sigs(TR, TO, TL, m, st), Co.Diff.sigs(Ag.Found(TR, TO, TL, m, st)), Co.Ifaces{Ag.Ifs(TR, TO, TL, st), Nil{}}, j, a, {==}), changed.far(~lim, ~TR, ~TO, ~TL, rest, m, st, r)}

# what the engine says of the defs of the group has names of the group
def known.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, js: Names(), +ks: Names(), +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, c: Gr.Closed(js, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))) -> Gr.Known(js, ks, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, r) = c
      Tuple{(%Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, j, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Oj.ifs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, j)) : St.Sub(Gr.Iface.names(_), ks);
          Gr.iface.names(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), j), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), ks, a)), known.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, ks, h, n, r)}

# Objects
# -------

def made.sub(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, d: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +o: Wk.Out<TO>, +ks: Names(), +c: Gr.Known(ks, ks, Bd.Known.ifaces(kn)), u: St.Sub(Co.Def.names(d), ks), e: {Some{o} == Wk.Known.made(~lim, ~TO, ~mk, d, kn, s) : Maybe<&2, Wk.Out<TO>>}) -> St.Sub(Wk.Out.names(TO, o), ks):
  match d:
    case Some{+d0}:
      %Equal.sym(Names(), Wk.Out.names(TO, o), Na.Scoped(~lim, d0, kn), Na.made.names(~lim, ~TO, ~mk, d0, kn, s, o, Equal.sym(Maybe<&2, Wk.Out<TO>>, Some{o}, Wk.Known.made(~lim, ~TO, ~mk, Some{d0}, kn, s), e))) : St.Sub(_, ks)
      Gr.scoped.sub(~lim, Bd.Def.names(d0), Bd.Known.ifaces(kn), ks, c, u)
    case None{}:
      Kt.none.some(Wk.Out<TO>, St.Sub(Wk.Out.names(TO, o), ks), o, Equal.sym(Maybe<&2, Wk.Out<TO>>, Some{o}, None{}, e))

def right.sub(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, x: Maybe<&2, Wk.Out<TO>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +c: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Wk.Out<TO>, e: {x == Some{o} : Maybe<&2, Wk.Out<TO>>}, r: Oj.Right(~TO, ~hom, x, Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), s, k), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)))) -> St.Sub(Wk.Out.names(TO, o), ks):
  match x:
    case None{}:
      Kt.none.some(Wk.Out<TO>, St.Sub(Wk.Out.names(TO, o), ks), o, e)
    case Some{+a}:
      (f, _) = r
      %Kt.some.inj(Wk.Out<TO>, a, o, e) : St.Sub(Wk.Out.names(TO, _), ks)
      made.sub(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, a, ks, known.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, ks, ks, h, n, c), Gr.closed.at(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, c, i), f)

# FACT: an object of the group comes from names of the group
def object.sub(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +c: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Wk.Out<TO>, e: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}) -> St.Sub(Wk.Out.names(TO, o), ks):
  right.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s), h, n, ks, c, k, i, s, o, e, Oj.objects.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, s))

# Drops
# -----

# a user k of one of the names js
def User(+js: Names(), +us: Nm.Trie<Names()>, +k: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, x => K.P2(St.In(js, x), {Us.Reg(us, x, k) == True{} : Bool})>

def user.step(b: Bool, +j: List<&2, Word(8n)>, +rest: Names(), +us: Nm.Trie<Names()>, +s: Co.Picked, +k: List<&2, Word(8n)>, +e: {Co.Names.has(Co.Users.get(us, j), k) == b : Bool}, h: {Bool.or(b, Co.Names.has(Co.Picked.names(s), k)) == True{} : Bool}) -> Either<&2, &2, St.In(Co.Picked.names(s), k), User(Con{j, rest}, us, k)>:
  match b:
    case True{}:
      Inr{(j, (St.in.here(j, rest), e))}
    case False{}:
      Inl{h}

def user.of(+j: List<&2, Word(8n)>, +rest: Names(), +us: Nm.Trie<Names()>, +s: Co.Picked, +k: List<&2, Word(8n)>, h: Either<&2, &2, St.In(Co.Picked.names(Co.Picked.adds(Co.Users.get(us, j), s)), k), User(rest, us, k)>) -> Either<&2, &2, St.In(Co.Picked.names(s), k), User(Con{j, rest}, us, k)>:
  match h:
    case Inl{a}:
      user.step(Co.Names.has(Co.Users.get(us, j), k), j, rest, us, s, k, {==}, St.adds.inv(Co.Users.get(us, j), s, k, a))
    case Inr{u}:
      (+x, y) = u
      (a, c) = y
      Inr{(x, (St.in.there(j, rest, x, a), c))}

# FACT: each of all users is a user of one of the names
def all.inv(js: Names(), +us: Nm.Trie<Names()>, +s: Co.Picked, +k: List<&2, Word(8n)>, h: St.In(Co.Picked.names(Co.Users.all(js, us, s)), k)) -> Either<&2, &2, St.In(Co.Picked.names(s), k), User(js, us, k)>:
  match js:
    case Nil{}:
      Inl{h}
    case Con{+j, +rest}:
      user.of(j, rest, us, s, k, all.inv(rest, us, Co.Picked.adds(Co.Users.get(us, j), s), k, h))

# the group, one of its defs, and an object of it
def has.sub(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, c: Maybe<&2, Wk.Out<TO>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +x: List<&2, Word(8n)>, e: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == c : Maybe<&2, Wk.Out<TO>>}, y: {Gu.Has(TO, c, x) == True{} : Bool}) -> St.In(ks, x):
  match c:
    case Some{+o}:
      Gr.sub.at(Wk.Out.names(TO, o), ks, x, object.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ks, cl, k, i, s, o, e), y)
    case None{}:
      K.ff(St.In(ks, x), y)

def or3.if(a: Bool, b: Bool, -c: Bool, -G: Data, h: {Bool.or(a, Bool.or(b, c)) == True{} : Bool}, x: {a == True{} : Bool} -> G, y: {b == True{} : Bool} -> G, z: {c == True{} : Bool} -> G) -> G:
  match a b:
    case True{} _:
      x({==})
    case False{} True{}:
      y({==})
    case False{} False{}:
      z(h)

# a name that an object of the def k comes from is in the group
def comes.sub(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, e: Maybe<&2, Co.Entry<TO>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +x: List<&2, Word(8n)>, +ee: {Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k) == e : Maybe<&2, Co.Entry<TO>>}, y: {Gu.Comes(TO, e, x) == True{} : Bool}) -> St.In(ks, x):
  match e:
    case None{}:
      K.ff(St.In(ks, x), y)
    case Some{Co.Entry{+js, +c, +v, +t}}:
      +en = {Some{Co.Entry{js, c, v, t}} : Maybe<&2, Co.Entry<TO>>}
      or3.if(Gu.Has(TO, c, x), Gu.Has(TO, v, x), Gu.Has(TO, t, x), St.In(ks, x), y, a => has.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, c, h, n, ks, cl, k, i, Nt.Side.call{}, x, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), en, ee) : {Co.Entry.out(TO, _, Nt.Side.call{}) == c : Maybe<&2, Wk.Out<TO>>}; {==}), a), a => has.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, v, h, n, ks, cl, k, i, Nt.Side.value{}, x, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), en, ee) : {Co.Entry.out(TO, _, Nt.Side.value{}) == v : Maybe<&2, Wk.Out<TO>>}; {==}), a), a => has.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, t, h, n, ks, cl, k, i, Nt.Side.tree{}, x, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), en, ee) : {Co.Entry.out(TO, _, Nt.Side.tree{}) == t : Maybe<&2, Wk.Out<TO>>}; {==}), a))

def out.miss(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, c: Maybe<&2, Wk.Out<TO>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +cs: Co.Picked, +g: St.Good(cs), +f: Gr.Far(ks, Co.Picked.names(cs)), e: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == c : Maybe<&2, Wk.Out<TO>>}) -> {Co.Out.hit(TO, c, cs) == False{} : Bool}:
  match c:
    case Some{+o}:
      %Equal.sym(Bool, Co.Picked.misses(Wk.Out.names(TO, o), cs), True{}, Gr.misses.far(Wk.Out.names(TO, o), cs, ks, g, object.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ks, cl, k, i, s, o, e), f)) : {Bool.not(_) == False{} : Bool}
      {==}
    case None{}:
      {==}

# no object of the def k comes from a name of cs
def entry.miss(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, e: Maybe<&2, Co.Entry<TO>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +cs: Co.Picked, +g: St.Good(cs), +f: Gr.Far(ks, Co.Picked.names(cs)), +ee: {Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k) == e : Maybe<&2, Co.Entry<TO>>}) -> {Co.Entry.hit(TO, e, cs) == False{} : Bool}:
  match e:
    case None{}:
      {==}
    case Some{Co.Entry{+js, +c, +v, +t}}:
      +en = {Some{Co.Entry{js, c, v, t}} : Maybe<&2, Co.Entry<TO>>}
      Bo.or.f.i(Bool.or(Co.Out.hit(TO, c, cs), Co.Out.hit(TO, v, cs)), Co.Out.hit(TO, t, cs), Bo.or.f.i(Co.Out.hit(TO, c, cs), Co.Out.hit(TO, v, cs), out.miss(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, c, h, n, ks, cl, k, i, Nt.Side.call{}, cs, g, f, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), en, ee) : {Co.Entry.out(TO, _, Nt.Side.call{}) == c : Maybe<&2, Wk.Out<TO>>}; {==})), out.miss(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, v, h, n, ks, cl, k, i, Nt.Side.value{}, cs, g, f, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), en, ee) : {Co.Entry.out(TO, _, Nt.Side.value{}) == v : Maybe<&2, Wk.Out<TO>>}; {==}))), out.miss(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, t, h, n, ks, cl, k, i, Nt.Side.tree{}, cs, g, f, (%Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), en, ee) : {Co.Entry.out(TO, _, Nt.Side.tree{}) == t : Maybe<&2, Wk.Out<TO>>}; {==})))

def far.of(js: Names(), +cs: Names(), f: Gr.Far(js, cs)) -> Gr.Far(js, Co.Picked.names(Co.Picked.of(cs))):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      (a, r) = f
      Tuple{Ag.not.in(Co.Names.has(Co.Picked.names(Co.Picked.of(cs)), j), Co.Names.has(cs, j), x => St.of.inv(cs, j, x), a), far.of(rest, cs, r)}

# a name that the def k uses is in the group
def used.sub(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +x: List<&2, Word(8n)>, +w: Gu.No(Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), eb: {Sd.Name.is_eq(k, x) == b : Bool}, e: St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), x)) -> St.In(ks, x):
  match b:
    case True{}:
      %Np.name.eq(k, x, eb) : St.In(ks, _)
      i
    case False{}:
      comes.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), h, n, ks, cl, k, i, x, {==}, Gu.narrow.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, x, eb, w, e))

# k is a user of a name of cs, which is not in the group
def user.no(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, -G: Type, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +cs: Names(), +f: Gr.Far(ks, cs), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Wk.Out<TO>, +eo: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}, +w: Gu.No(Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))),
  u: Either<&2, &2, St.In(Nil{}, k), User(cs, Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k)>) -> G:
  match u:
    case Inl{a}:
      K.ff(G, a)
    case Inr{y}:
      (+x, z) = y
      (a, b) = z
      +st = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)
      +e = {(%Oj.used.names(TO, Ag.Entry.at(TR, TO, TL, st, k), s, o, eo) : St.In(_, x); Gu.exact.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k, x, b)) : St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, k)), x)}
      Df.no.both(G, Co.Names.has(cs, x), a, Gr.far.at(ks, cs, x, f, used.sub(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Sd.Name.is_eq(k, x), h, n, ks, cl, k, i, x, w, {==}, e)))

def marked.no(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, b: Bool, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +cs: Names(), +f: Gr.Far(ks, cs), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Wk.Out<TO>, +eo: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}, +w: Gu.No(Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))),
  e: {Co.Names.has(Co.Picked.names(Co.Users.all(cs, Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Picked.empty())), k) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      user.no(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, {True{} == False{} : Bool}, h, n, ks, cl, cs, f, k, i, s, o, eo, w, all.inv(cs, Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Picked.empty(), k, e))

def dropped.if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, wide: Bool, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +cs: Names(), +f: Gr.Far(ks, cs), +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Wk.Out<TO>, +eo: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}, w: {Co.Engine.is_wide(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == wide : Bool}) ->
  St.Out(Co.Names.dropped(TO, wide, Co.Picked.names(Co.Users.all(cs, Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Picked.empty())), cs, Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), k):
  match wide:
    case False{}:
      marked.no(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Names.has(Co.Picked.names(Co.Users.all(cs, Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Picked.empty())), k), h, n, ks, cl, cs, f, k, i, s, o, eo, w, {==})
    case True{}:
      Pk.hit.miss(TO, Co.Picked.names(Co.Users.all(cs, Co.Engine.users(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Picked.empty())), Co.Picked.of(cs), Co.Engine.entries(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k, entry.miss(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), h, n, ks, cl, k, i, Co.Picked.of(cs), St.of.good(cs), far.of(ks, cs, f), {==}))

# FACT: a move that leaves the defs of the group as they are, and what our solver says, keeps an
# entry of the group that has an object
def entry.stays(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +m: Mv.Move, +ks: Names(), +cl: Gr.Closed(ks, ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +u: Stay(ks, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), +sq: {Ag.Same(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == True{} : Bool}, +k: List<&2, Word(8n)>, +i: St.In(ks, k), +s: Nt.Side, +o: Wk.Out<TO>, +eo: {Co.Entry.out(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), s) == Some{o} : Maybe<&2, Wk.Out<TO>>}) ->
  {Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k) == Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k) : Maybe<&2, Co.Entry<TO>>}:
  +st = Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)
  +fa = {again.far(TR, TO, TL, ks, m, st, ks, cl, defs.far(TR, TO, TL, ks, m, st, u), sigs.far(TR, TO, TL, ks, m, st, u), sq, St.sub.refl(ks)) : Gr.Far(ks, Ag.Again(TR, TO, TL, m, st))}
  Equal.trans(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k), Nm.Trie.get(Co.Entry<TO>, k, Co.Entries.drop(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st))), Ag.Entry.at(TR, TO, TL, st, k),
    Hi.entry.stays(~lim, ~TR, ~TO, ~TL, m, st, k, Gr.far.at(ks, Ag.Again(TR, TO, TL, m, st), k, fa, i)),
    En.drop.out(TO, Ag.Dropped(~lim, ~TR, ~TO, ~TL, m, st), Co.Engine.entries(TR, TO, TL, st), k, dropped.if(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Engine.is_wide(TR, TO, TL, st), h, n, ks, cl, Co.Ifaces.changed(Ag.Redone(~lim, ~TR, ~TO, ~TL, m, st)), changed.far(~lim, ~TR, ~TO, ~TL, ks, m, st, fa), k, i, s, o, eo, {==})))
