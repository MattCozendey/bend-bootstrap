# The engine: the names that a def depends on are kept
# ====================================================

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../core.bend as Co
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./diff.bend as Df
import ./direct.bend as Di
import ./prims.bend as Pr
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/Wasm/Link/impl.bend as Lk2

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

def new.keep(f: Co.Fit, +o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +i: List<&2, Word(8n)>, h: St.In(Co.Picked.names(Hi.From(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st)), i)) -> St.In(Co.Picked.names(Hi.New.if(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, f, o, j, st)), i):
  match f:
    case Co.Fit.all{}:
      h
    case Co.Fit.own{}:
      St.add.keep(j, Hi.From(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), i, h)
    case Co.Fit.no{}:
      homes.keep(Hi.Homes(~Ob.Obj, ~Bui.Obj.homes, o), Hi.From(Ob.Obj, Ob.Obj, Lk2.Linked, o, j, st), i, h)

# those that the object o comes from
def new.out(+o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +i: List<&2, Word(8n)>, h: St.In(Wk.Out.names(Ob.Obj, o), i)) -> St.In(Co.Picked.names(Hi.New(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, j, st)), i):
  new.keep(Hi.Fits(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, j, st), o, j, st, i, St.adds.here(Wk.Out.names(Ob.Obj, o), Co.Picked.of(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), i, St.of.good(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), h))

# and the old ones, when j has an object
def new.used(+o: Wk.Out<Ob.Obj>, +j: List<&2, Word(8n)>, +st: Eg.Engine, +i: List<&2, Word(8n)>, h: St.In(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), i)) -> St.In(Co.Picked.names(Hi.New(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, j, st)), i):
  new.keep(Hi.Fits(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, j, st), o, j, st, i, St.adds.keep(Wk.Out.names(Ob.Obj, o), Co.Picked.of(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j))), i, St.of.here(Eg.Entry.used(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), i, h)))

# Names in the term
# -----------------

def renewed.in(d: Maybe<&2, Bk.Def>, +old: List<&2, List<&2, Word(8n)>>, +i: List<&2, Word(8n)>, u: St.In(Co.Def.names(d), i)) -> St.In(Co.Picked.names(Co.Names.renewed(d, old)), i):
  match d:
    case Some{+d0}:
      St.adds.here(Bd.Def.names(d0), Co.Picked.of(old), i, St.of.good(old), u)
    case None{}:
      K.ff(St.In(Nil{}, i), u)

def out.names(o: Dr.Opt, +ks: List<&2, List<&2, Word(8n)>>) -> {Wk.Out.names(Ob.Obj, Wk.Out.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, o, ks)) == ks : List<&2, List<&2, Word(8n)>>}:
  match o:
    case Dr.Opt{_, _}:
      {==}

# the names that an object of the def d comes from, when kn is known
def Scoped(d: Bk.Def, kn: Bd.Known) -> List<&2, List<&2, Word(8n)>>:
  Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), Bd.Known.ifaces(kn)))

def known.names(+d: Bk.Def, kn: Bd.Known, +s: Nt.Side) -> {Wk.Out.names(Ob.Obj, Bui.Known.out(kn, s, d)) == Scoped(d, kn) : List<&2, List<&2, Word(8n)>>}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      out.names(Bd.Def.opt(~Tune.limits(), s, n, fd, sg, Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(Bd.Scope.of(~Tune.limits(), Bd.Def.names(d), ifs)))

def some.eq(-A: Data, +x: A, +y: A, e: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, x), Some{x}, Some{y}, e)

# an object that is made of d has these names
def made.names(+d: Bk.Def, +kn: Bd.Known, +s: Nt.Side, +o: Wk.Out<Ob.Obj>, f: {Bui.Known.made(Some{d}, kn, s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}) -> {Wk.Out.names(Ob.Obj, o) == Scoped(d, kn) : List<&2, List<&2, Word(8n)>>}:
  %some.eq(Wk.Out<Ob.Obj>, Bui.Known.out(kn, s, d), o, f) : {Wk.Out.names(Ob.Obj, _) == Scoped(d, kn) : List<&2, List<&2, Word(8n)>>}
  known.names(d, kn, s)

def term.made(d: Maybe<&2, Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +o: Wk.Out<Ob.Obj>, +i: List<&2, Word(8n)>, u: St.In(Co.Def.names(d), i), f: {Bui.Known.made(d, kn, s) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}) -> St.In(Wk.Out.names(Ob.Obj, o), i):
  match d:
    case Some{+d0}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Wk.Out.names(Ob.Obj, o), Scoped(d0, kn), made.names(d0, kn, s, o, f)) : St.In(_, i)
      Di.direct(~Tune.limits(), Bd.Def.names(d0), Bd.Known.ifaces(kn), i, u)
    case None{}:
      K.ff(St.In(Wk.Out.names(Ob.Obj, o), i), u)

def term.move(b: Bool, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k) == b : Bool}, u: St.In(Co.Def.names(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st))), i),
  ih: St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i) -> St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i)) -> St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st), k)), i):
  match b:
    case True{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st), k)), Hi.Renewed(Ob.Obj, Ob.Obj, Lk2.Linked, m, st, k), Hi.names.again(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st, k, e)) : St.In(_, i)
      renewed.in(Nm.Trie.get(Bk.Def, k, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st)), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i, u)
    case False{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st), k)), Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), Hi.names.stay(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st, k, e)) : St.In(_, i)
      ih((%Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k), Nm.Trie.get(Bk.Def, k, Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st)), Ag.def.stays(Ob.Obj, Ob.Obj, Lk2.Linked, m, st, k, Ag.not.in(Co.Names.has(Df.Ds(Ag.Found(Ob.Obj, Ob.Obj, Lk2.Linked, m, st)), k), Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k), x => Ag.again.def(Ob.Obj, Ob.Obj, Lk2.Linked, m, st, k, x), e))) : St.In(Co.Def.names(_), i);
        u : St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i)))

def term.keep(b: Bool, +o: Wk.Out<Ob.Obj>, +s: Nt.Side, +j: List<&2, Word(8n)>, +st: Eg.Engine, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, f: {Hi.Made(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, st, s, j) == Some{o} : Maybe<&2, Wk.Out<Ob.Obj>>}, u: St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i),
  ih: St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i) -> St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i)) -> St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, s, j, st), k)), i):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, s, j, st), _)), i)
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, s, j, st), j)), Co.Picked.names(Hi.New(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, j, st)), Hi.kept.names(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, s, j, st)) : St.In(_, i)
      new.out(o, j, st, i, term.made(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j), Eg.Engine.known(st), s, o, i, (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, _)), i); u : St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, j)), i)), f))
    case False{}:
      %Equal.sym(Maybe<&2, Co.Entry<Ob.Obj>>, Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Engine.keep(o, s, j, st), k), Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k), Hi.kept.other(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, s, j, st, k, e)) : St.In(Eg.Entry.names(_), i)
      ih(u)

# FACT: a def uses the names in its term
def term.ok(h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, u: St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, h, n), k)), i)) -> St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, h, n), k)), i):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      term.move(Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)), k), m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), k, i, {==}, u, x => term.ok(rest, n, k, i, x))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, st => St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i) -> St.In(Eg.Entry.names(Ag.Entry.at(Ob.Obj, Ob.Obj, Lk2.Linked, st, k)), i), s, j, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), x => term.ok(rest, n, k, i, x), +o => f => e => x => term.keep(Sd.Name.is_eq(j, k), o, s, j, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), k, i, {==}, f, (%Hi.keep.defs(~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Bui.Obj.homes, o, s, j, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)) : St.In(Co.Def.names(Nm.Trie.get(Bk.Def, k, _)), i); x : St.In(Co.Def.names(Ag.Def.at(Ob.Obj, Ob.Obj, Lk2.Linked, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), k)), i)), y => term.ok(rest, n, k, i, y)))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(Ob.Obj, Ob.Obj, Lk2.Linked, rt => ds => kn => es => us => ws => St.In(Co.Def.names(Nm.Trie.get(Bk.Def, k, ds)), i) -> St.In(Eg.Entry.names(Nm.Trie.get(Co.Entry<Ob.Obj>, k, es)), i), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), pl, la, x => term.ok(rest, n, k, i, x))(u)

# What a primitive comes from
# ---------------------------

# k looks at each of the names js, or is it
def Seen.all(js: List<&2, List<&2, Word(8n)>>, -ws: Nm.Trie<Co.Picked>, -k: List<&2, Word(8n)>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k))

def looks.good(h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>) -> Us.Looks.good(Eg.Engine.lookers(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, h, n))):
  match h:
    case Nil{}:
      Us.looks.good.empty()
    case Con{Op.Op.move{+m}, +rest}:
      Us.looks.good.adds(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)), Eg.Engine.lookers(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)), looks.good(rest, n))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = looks.good(rest, n)
      Hi.made.rest(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, rt => ds => kn => ws => Us.Looks.good(ws), s, j, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(Ob.Obj, Ob.Obj, Lk2.Linked, rt => ds => kn => es => us => ws => Us.Looks.good(ws), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), pl, la, looks.good(rest, n))

def seen.again(js: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +st: Eg.Engine, +g: Us.Looks.good(Eg.Engine.lookers(st)), +k: List<&2, Word(8n)>, +e: St.In(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k), +s: St.Sub(js, Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k))) -> Seen.all(js, Eg.Engine.lookers(Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st)), k):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{Us.looks.here(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Eg.Engine.lookers(st), g, k, j, e, K.p2.fst(St.In(Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k), j), St.Sub(rest, Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k)), s)),
        seen.again(rest, m, st, g, k, e, K.p2.snd(St.In(Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k), j), St.Sub(rest, Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k)), s))}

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

def looks.move(b: Bool, +m: Mv.Move, +st: Eg.Engine, +g: Us.Looks.good(Eg.Engine.lookers(st)), +k: List<&2, Word(8n)>, +e: {Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k) == b : Bool}, +ih: Seen.all(Eg.Prims.names(Eg.Engine.defs(st), k), Eg.Engine.lookers(st), k)) ->
  Seen.all(Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k), Eg.Engine.lookers(Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st)), k):
  match b:
    case True{}:
      seen.again(Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k), m, st, g, k, e, St.sub.refl(Eg.Prims.names(Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k)))
    case False{}:
      %Pr.names.same(Eg.Engine.defs(st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), k, looked.stay(Ob.Obj, Ob.Obj, Lk2.Linked, Eg.Prims.names(Eg.Engine.defs(st), k), m, st, k, e, St.sub.refl(Eg.Prims.names(Eg.Engine.defs(st), k)), ih)) : Seen.all(_, Eg.Engine.lookers(Mv.Move.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, m, st)), k)
      seen.keep(Eg.Prims.names(Eg.Engine.defs(st), k), Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Mv.Move.defs(Ob.Obj, Ob.Obj, Lk2.Linked, m, st), Eg.Engine.lookers(st), k, ih)

def look.self(+k: List<&2, Word(8n)>, -ws: Nm.Trie<Co.Picked>) -> {Bool.or(Sd.Name.is_eq(k, k), Us.LookReg(ws, k, k)) == True{} : Bool}:
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Us.LookReg(ws, k, k)) == True{} : Bool}
  {==}

# FACT: a def looks at the names that its answer comes from
def looks.ok(h: Op.Ops(Ob.Obj, Lk2.Linked), +n: Op.Seed<Ob.Obj>, +k: List<&2, Word(8n)>) -> Seen.all(Eg.Prims.names(Eg.Engine.defs(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, h, n)), k), Eg.Engine.lookers(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, h, n)), k):
  match h:
    case Nil{}:
      Tuple{look.self(k, Nm.Trie.empty{}), Unit{}}
    case Con{Op.Op.move{+m}, +rest}:
      looks.move(Co.Names.has(Ag.Again(Ob.Obj, Ob.Obj, Lk2.Linked, m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n)), k), m, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), looks.good(rest, n), k, {==}, looks.ok(rest, n, k))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = looks.ok(rest, n, k)
      Hi.made.rest(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, rt => ds => kn => ws => Seen.all(Eg.Prims.names(ds, k), ws, k), s, j, Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(Ob.Obj, Ob.Obj, Lk2.Linked, rt => ds => kn => es => us => ws => Seen.all(Eg.Prims.names(ds, k), ws, k), Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk2.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~Eg.Link.none, rest, n), pl, la, looks.ok(rest, n, k))
