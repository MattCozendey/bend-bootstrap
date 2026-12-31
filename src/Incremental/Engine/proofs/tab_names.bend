# The engine: the names that a def depends on are kept
# ====================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../core.bend as Co
import ../../../Compiler/shared.bend as Cfg
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./diff.bend as Df
import ./direct.bend as Di
import ./prims.bend as Pr
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ../../../Targets/shared/walk.bend as Wk

# The names of an entry with a new object
# ----------------------------------------

def homes.keep(hs: List<&2, Nt.Home>, +r: Co.Picked, +i: List<&2, Word(8n)>, h: St.In(Co.Picked.names(r), i)) -> St.In(Co.Picked.names(Co.Homes.names(hs, r)), i):
  match hs:
    case Nil{}:
      h
    case Con{Nt.Home.def{_, +k}, +rest}:
      homes.keep(rest, Co.Picked.add(k, r), i, St.add.keep(k, r, i, h))
    case Con{Nt.Home.rt{}, +rest}:
      homes.keep(rest, r, i, h)

def new.keep(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, f: Co.Fit, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +i: List<&2, Word(8n)>, h: St.In(Co.Picked.names(Hi.From(TR, TO, TL, o, j, st)), i)) -> St.In(Co.Picked.names(Hi.New.if(~TR, ~TO, ~TL, ~hom, f, o, j, st)), i):
  match f:
    case Co.Fit.all{}:
      h
    case Co.Fit.own{}:
      St.add.keep(j, Hi.From(TR, TO, TL, o, j, st), i, h)
    case Co.Fit.no{}:
      homes.keep(Hi.Homes(~TO, ~hom, o), Hi.From(TR, TO, TL, o, j, st), i, h)

# those that the object o comes from
def new.out(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +i: List<&2, Word(8n)>, h: St.In(Wk.Out.names(TO, o), i)) -> St.In(Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), i):
  new.keep(~TR, ~TO, ~TL, ~hom, Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, j, st, i, St.adds.here(Wk.Out.names(TO, o), Co.Picked.of(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), i, St.of.good(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), h))

# and the old ones, when j has an object
def new.used(~TR: Data, ~TO: Data, ~TL: Data, ~hom: TO -> List<&2, Nt.Home>, +o: Wk.Out<TO>, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +i: List<&2, Word(8n)>, h: St.In(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), i)) -> St.In(Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), i):
  new.keep(~TR, ~TO, ~TL, ~hom, Hi.Fits(~TR, ~TO, ~TL, ~hom, o, j, st), o, j, st, i, St.adds.keep(Wk.Out.names(TO, o), Co.Picked.of(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j))), i, St.of.here(Co.Entry.used(TO, Ag.Entry.at(TR, TO, TL, st, j)), i, h)))

# Names in the term
# -----------------

def renewed.in(d: Maybe<&2, Bk.Def>, +old: List<&2, List<&2, Word(8n)>>, +i: List<&2, Word(8n)>, u: St.In(Co.Def.names(d), i)) -> St.In(Co.Picked.names(Co.Names.renewed(d, old)), i):
  match d:
    case Some{+d0}:
      St.adds.here(Bd.Def.names(d0), Co.Picked.of(old), i, St.of.good(old), u)
    case None{}:
      K.ff(St.In(Nil{}, i), u)

def out.names(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>) -> {Wk.Out.names(TO, Wk.Out.of(~lim, ~TO, ~mk, o, ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match o:
    case Dr.Opt{_, _}:
      {==}

# the names that an object of the def d comes from, when kn is known
def Scoped(~lim: Cfg.Limits, d: Bk.Def, kn: Bd.Known) -> List<&2, List<&2, Word(8n)>>:
  Bd.Scope.names(Bd.Scope.of(~lim, Bd.Def.names(d), Bd.Known.ifaces(kn)))

def known.names(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +d: Bk.Def, kn: Bd.Known, +s: Nt.Side) -> {Wk.Out.names(TO, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d)) == Scoped(~lim, d, kn) : List<&2, List<&2, Word(8n)>>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      out.names(~lim, ~TO, ~mk, Bd.Def.opt(~lim, s, n, fd, sg, Bd.Scope.of(~lim, Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(Bd.Scope.of(~lim, Bd.Def.names(d), ifs)))

def some.eq(-A: Data, +x: A, +y: A, e: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, e)

# an object that is made of d has these names
def made.names(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, +d: Bk.Def, +kn: Bd.Known, +s: Nt.Side, +o: Wk.Out<TO>, f: {Wk.Known.made(~lim, ~TO, ~mk, Some{d}, kn, s) == Some{o} : Maybe<&2, Wk.Out<TO>>}) -> {Wk.Out.names(TO, o) == Scoped(~lim, d, kn) : List<&2, List<&2, Word(8n)>>}:
  %some.eq(Wk.Out<TO>, Wk.Known.out(~lim, ~TO, ~mk, kn, s, d), o, f) : {Wk.Out.names(TO, _) == Scoped(~lim, d, kn) : List<&2, List<&2, Word(8n)>>}
  known.names(~lim, ~TO, ~mk, d, kn, s)

def term.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, d: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +o: Wk.Out<TO>, +i: List<&2, Word(8n)>, u: St.In(Co.Def.names(d), i), f: {Wk.Known.made(~lim, ~TO, ~mk, d, kn, s) == Some{o} : Maybe<&2, Wk.Out<TO>>}) -> St.In(Wk.Out.names(TO, o), i):
  match d:
    case Some{+d0}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Wk.Out.names(TO, o), Scoped(~lim, d0, kn), made.names(~lim, ~TO, ~mk, d0, kn, s, o, f)) : St.In(_, i)
      Di.direct(~lim, Bd.Def.names(d0), Bd.Known.ifaces(kn), i, u)
    case None{}:
      K.ff(St.In(Wk.Out.names(TO, o), i), u)

def term.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, b: Bool, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, st), k) == b : Bool}, u: St.In(Co.Def.names(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(TR, TO, TL, m, st))), i),
  ih: St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, k)), i) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), i):
  match b:
    case True{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), Hi.Renewed(TR, TO, TL, m, st, k), Hi.names.again(~lim, ~TR, ~TO, ~TL, m, st, k, e)) : St.In(_, i)
      renewed.in(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(TR, TO, TL, m, st)), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i, u)
    case False{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st), k)), Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), Hi.names.stay(~lim, ~TR, ~TO, ~TL, m, st, k, e)) : St.In(_, i)
      ih((%Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(TR, TO, TL, st, k), Nm.Trie.get(Bk.Def, k, Mv.Move.defs(TR, TO, TL, m, st)), Ag.def.stays(TR, TO, TL, m, st, k, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(TR, TO, TL, m, st)), k), Co.Names.has(Ag.Again(TR, TO, TL, m, st), k), x => Ag.again.def(TR, TO, TL, m, st, k, x), e))) : St.In(Co.Def.names(_), i);
        u : St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, k)), i)))

def term.keep(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, b: Bool, +o: Wk.Out<TO>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Co.Engine<TR, TO, TL>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, f: {Hi.Made(~lim, ~TR, ~TO, ~TL, ~mk, st, s, j) == Some{o} : Maybe<&2, Wk.Out<TO>>}, u: St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, k)), i),
  ih: St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, k)), i) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k)), i):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), _)), i)
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), j)), Co.Picked.names(Hi.New(~TR, ~TO, ~TL, ~hom, o, j, st)), Hi.kept.names(~TR, ~TO, ~TL, ~hom, o, s, j, st)) : St.In(_, i)
      new.out(~TR, ~TO, ~TL, ~hom, o, j, st, i, term.made(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, st, j), Co.Engine.known(TR, TO, TL, st), s, o, i, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, _)), i); u : St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, j)), i)), f))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<TO>>, Ag.Entry.at(TR, TO, TL, Co.Engine.keep(~TR, ~TO, ~TL, ~hom, o, s, j, st), k), Ag.Entry.at(TR, TO, TL, st, k), Hi.kept.other(~TR, ~TO, ~TL, ~hom, o, s, j, st, k, e)) : St.In(Co.Entry.names(TO, _), i)
      ih(u)

# FACT: a def uses the names in its term
def term.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, u: St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), i)) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), i):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      term.move(~lim, ~TR, ~TO, ~TL, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, i, {==}, u, x => term.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, st => St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, st, k)), i) -> St.In(Co.Entry.names(TO, Ag.Entry.at(TR, TO, TL, st, k)), i), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), x => term.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x), +o => f => e => x => term.keep(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, Sd.Name.is_eq(j, k), o, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, i, {==}, f, (%Hi.keep.defs(~TR, ~TO, ~TL, ~hom, o, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)) : St.In(Co.Def.names(Nm.Trie.get(Bk.Def, k, _)), i); x : St.In(Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k)), i)), y => term.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, y)))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => St.In(Co.Def.names(Nm.Trie.get(Bk.Def, k, ds)), i) -> St.In(Co.Entry.names(TO, Nm.Trie.get(Co.Entry<TO>, k, es)), i), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, x => term.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k, i, x))(u)

# What a primitive comes from
# ---------------------------

# k looks at each of the names js, or is it
def Seen.all(js: List<&2, List<&2, Word(8n)>>, -ws: Nm.Trie<Co.Picked>, -k: List<&2, Word(8n)>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k))

def looks.good(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>) -> Us.Looks.good(Co.Engine.lookers(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))):
  match h:
    case Nil{}:
      Us.looks.good.empty()
    case Con{Op.Op.move{+m}, +rest}:
      Us.looks.good.adds(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), Mv.Move.defs(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), Co.Engine.lookers(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), looks.good(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = looks.good(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => Us.Looks.good(ws), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => Us.Looks.good(ws), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, looks.good(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))

def seen.again(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, js: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +g: Us.Looks.good(Co.Engine.lookers(TR, TO, TL, st)), +k: List<&2, Word(8n)>, +e: St.In(Ag.Again(TR, TO, TL, m, st), k), +s: St.Sub(js, Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k))) -> Seen.all(js, Co.Engine.lookers(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)), k):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{Us.looks.here(Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Engine.lookers(TR, TO, TL, st), g, k, j, e, K.p2.fst(St.In(Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k), j), St.Sub(rest, Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k)), s)),
        seen.again(~lim, ~TR, ~TO, ~TL, rest, m, st, g, k, e, K.p2.snd(St.In(Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k), j), St.Sub(rest, Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k)), s))}

def seen.keep(js: List<&2, List<&2, Word(8n)>>, +as: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<Co.Picked>, +k: List<&2, Word(8n)>, +s: Seen.all(js, ws, k)) -> Seen.all(js, Co.Lookers.adds(as, ds, ws), k):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{Us.looks.keep(as, ds, ws, j, k, K.p2.fst({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k), s)), seen.keep(rest, as, ds, ws, k, K.p2.snd({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k), s))}

# when k is not done again, the defs that it looks at are the same
def looked.stays.if(-R: Data, -O: Data, -L: Data, b: Bool, +m: Mv.Move, +st: Co.Engine<R, O, L>, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +o: St.Out(Ag.Again(R, O, L, m, st), k), +e: {Sd.Name.is_eq(j, k) == b : Bool}, +p: St.In(Co.Prims.names(Co.Engine.defs(R, O, L, st), k), j), +s: {Bool.or(b, Us.LookReg(Co.Engine.lookers(R, O, L, st), j, k)) == True{} : Bool}) ->
  {Ag.Def.at(R, O, L, st, j) == Nm.Trie.get(Bk.Def, j, Mv.Move.defs(R, O, L, m, st)) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      Ag.def.stays(R, O, L, m, st, j, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(R, O, L, m, st)), j), Co.Names.has(Ag.Again(R, O, L, m, st), k), x => (%Np.name.eq(j, k, e) : St.In(Ag.Again(R, O, L, m, st), _); Ag.again.def(R, O, L, m, st, j, x) : St.In(Ag.Again(R, O, L, m, st), k)), o))
    case False{}:
      Ag.def.stays(R, O, L, m, st, j, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(R, O, L, m, st)), j), Co.Names.has(Ag.Again(R, O, L, m, st), k), x => Ag.again.look(R, O, L, m, st, j, k, x, p, s), o))

def looked.stay(-R: Data, -O: Data, -L: Data, js: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +st: Co.Engine<R, O, L>, +k: List<&2, Word(8n)>, +o: St.Out(Ag.Again(R, O, L, m, st), k), +u: St.Sub(js, Co.Prims.names(Co.Engine.defs(R, O, L, st), k)), +s: Seen.all(js, Co.Engine.lookers(R, O, L, st), k)) -> K.Same(Bk.Def, js, Co.Engine.defs(R, O, L, st), Mv.Move.defs(R, O, L, m, st)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{looked.stays.if(R, O, L, Sd.Name.is_eq(j, k), m, st, k, j, o, {==}, K.p2.fst(St.In(Co.Prims.names(Co.Engine.defs(R, O, L, st), k), j), St.Sub(rest, Co.Prims.names(Co.Engine.defs(R, O, L, st), k)), u), K.p2.fst({Us.Seen(Co.Engine.lookers(R, O, L, st), j, k) == True{} : Bool}, Seen.all(rest, Co.Engine.lookers(R, O, L, st), k), s)),
        looked.stay(R, O, L, rest, m, st, k, o, K.p2.snd(St.In(Co.Prims.names(Co.Engine.defs(R, O, L, st), k), j), St.Sub(rest, Co.Prims.names(Co.Engine.defs(R, O, L, st), k)), u), K.p2.snd({Us.Seen(Co.Engine.lookers(R, O, L, st), j, k) == True{} : Bool}, Seen.all(rest, Co.Engine.lookers(R, O, L, st), k), s))}

def looks.move(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, b: Bool, +m: Mv.Move, +st: Co.Engine<TR, TO, TL>, +g: Us.Looks.good(Co.Engine.lookers(TR, TO, TL, st)), +k: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(TR, TO, TL, m, st), k) == b : Bool}, +ih: Seen.all(Co.Prims.names(Co.Engine.defs(TR, TO, TL, st), k), Co.Engine.lookers(TR, TO, TL, st), k)) ->
  Seen.all(Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k), Co.Engine.lookers(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)), k):
  match b:
    case True{}:
      seen.again(~lim, ~TR, ~TO, ~TL, Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k), m, st, g, k, e, St.sub.refl(Co.Prims.names(Mv.Move.defs(TR, TO, TL, m, st), k)))
    case False{}:
      %Pr.names.same(Co.Engine.defs(TR, TO, TL, st), Mv.Move.defs(TR, TO, TL, m, st), k, looked.stay(TR, TO, TL, Co.Prims.names(Co.Engine.defs(TR, TO, TL, st), k), m, st, k, e, St.sub.refl(Co.Prims.names(Co.Engine.defs(TR, TO, TL, st), k)), ih)) : Seen.all(_, Co.Engine.lookers(TR, TO, TL, Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, st)), k)
      seen.keep(Co.Prims.names(Co.Engine.defs(TR, TO, TL, st), k), Ag.Again(TR, TO, TL, m, st), Mv.Move.defs(TR, TO, TL, m, st), Co.Engine.lookers(TR, TO, TL, st), k, ih)

def look.self(+k: List<&2, Word(8n)>, -ws: Nm.Trie<Co.Picked>) -> {Bool.or(Sd.Name.is_eq(k, k), Us.LookReg(ws, k, k)) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Us.LookReg(ws, k, k)) == True{} : Bool}
  {==}

# FACT: a def looks at the names that its answer comes from
def looks.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +k: List<&2, Word(8n)>) -> Seen.all(Co.Prims.names(Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), Co.Engine.lookers(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k):
  match h:
    case Nil{}:
      Tuple{look.self(k, Nm.Trie.empty{}), Unit{}}
    case Con{Op.Op.move{+m}, +rest}:
      looks.move(~lim, ~TR, ~TO, ~TL, Co.Names.has(Ag.Again(TR, TO, TL, m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)), k), m, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), looks.good(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), k, {==}, looks.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = looks.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k)
      Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => Seen.all(Co.Prims.names(ds, k), ws, k), s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => Seen.all(Co.Prims.names(ds, k), ws, k), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, looks.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n, k))
