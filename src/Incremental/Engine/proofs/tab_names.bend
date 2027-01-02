# The engine: the names that a def depends on are kept
# ====================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./users.bend as Us
import ./moves.bend as Mv
import ./diff.bend as Df
import ./direct.bend as Di
import ./prims.bend as Pr
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By

# The names of an entry with a new object
# ----------------------------------------

def homes.keep(hs: List<&2, Nt.Home>, +r: Eg.Picked, +i: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(r), i)) -> St.In(Eg.Picked.names(Eg.Homes.names(hs, r)), i):
  match hs:
    case Nil{}:
      h
    case Con{Nt.Home.def{_, +k}, +rest}:
      homes.keep(rest, Eg.Picked.add(k, r), i, St.add.keep(k, r, i, h))
    case Con{Nt.Home.rt{}, +rest}:
      homes.keep(rest, r, i, h)

def new.keep(f: Eg.Fit, +o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +i: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(Hi.From(o, j, st)), i)) -> St.In(Eg.Picked.names(Hi.New.if(f, o, j, st)), i):
  match f:
    case Eg.Fit.all{}:
      h
    case Eg.Fit.own{}:
      St.add.keep(j, Hi.From(o, j, st), i, h)
    case Eg.Fit.no{}:
      homes.keep(Hi.Homes(o), Hi.From(o, j, st), i, h)

# those that the object o comes from
def new.out(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +i: List<&2, Word(8n)>, h: St.In(Bui.Out.names(o), i)) -> St.In(Eg.Picked.names(Hi.New(o, j, st)), i):
  new.keep(Hi.Fits(o, j, st), o, j, st, i,
    St.adds.here(Bui.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(st, j))), i, St.of.good(Eg.Entry.used(Ag.Entry.at(st, j))), h))

# and the old ones, when j has an object
def new.used(+o: Bui.Out, +j: List<&2, Word(8n)>, +st: Eg.Engine, +i: List<&2, Word(8n)>, h: St.In(Eg.Entry.used(Ag.Entry.at(st, j)), i)) -> St.In(Eg.Picked.names(Hi.New(o, j, st)), i):
  new.keep(Hi.Fits(o, j, st), o, j, st, i,
    St.adds.keep(Bui.Out.names(o), Eg.Picked.of(Eg.Entry.used(Ag.Entry.at(st, j))), i, St.of.here(Eg.Entry.used(Ag.Entry.at(st, j)), i, h)))

# the names that an object of the def d comes from, when kn is known
def Scoped(d: Bk.Def, kn: Bd.Known) -> List<&2, List<&2, Word(8n)>>:
  Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), Bd.Known.ifaces(kn)))

# an object that is made of d has these names
def made.names(+d: Bk.Def, +kn: Bd.Known, +s: Nt.Side, +o: Bui.Out, f: {Bui.Known.made(Some{d}, kn, s) == Some{o} : Maybe<&2, Bui.Out>}) -> {Bui.Out.names(o) == Scoped(d, kn) : List<&2, List<&2, Word(8n)>>}:
  %Equal.cong(Maybe<&2, Bui.Out>, Bui.Out, m => Maybe.default(&2, Bui.Out, m, Bui.Known.out(kn, s, d)), Some{Bui.Known.out(kn, s, d)}, Some{o}, f) : {Bui.Out.names(_) == Scoped(d, kn) : List<&2, List<&2, Word(8n)>>}
  {\{Bd.Known: +n => +sg => +ifs => +fd => {\{Dr.Opt: _ => _ => {==}; \{}} : @o2: Dr.Opt -> {Bui.Out.names(Bui.Out.of(o2, Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), ifs)))) == Bd.Scope.names(Bd.Scope.of(Bd.Def.names(d), ifs)) : List<&2, List<&2, Word(8n)>>}}(Bd.Def.opt(s, n, fd, sg, Bd.Scope.of(Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d)); \{}} : @kn2: Bd.Known -> {Bui.Out.names(Bui.Known.out(kn2, s, d)) == Scoped(d, kn2) : List<&2, List<&2, Word(8n)>>}}(kn)

# FACT: a def uses the names in its term
def term.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +u: St.In(Eg.Def.names(Ag.Def.at(Op.run(h, n), k)), i)) -> St.In(Eg.Entry.names(Ag.Entry.at(Op.run(h, n), k)), i):
  match h:
    case Nil{}:
      u
    case Con{Op.Op.move{+m}, +rest}:
      By.bool.of(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), b => St.In(Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k)), i), +e2 => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k)), Hi.Renewed(m, Op.run(rest, n), k), Hi.names.again(m, Op.run(rest, n), k, e2)) : St.In(_, i); By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, Op.run(rest, n))), +d => @u2: St.In(Eg.Def.names(d), i) -> St.In(Eg.Picked.names(Eg.Names.renewed(d, Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)))), i), u2 => K.ff(St.In(Nil{}, i), u2), +d0 => u2 => St.adds.here(Bd.Def.names(d0), Eg.Picked.of(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k))), i, St.of.good(Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k))), u2))(u)), +e2 => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Mv.Move.run(m, Op.run(rest, n)), k)), Eg.Entry.names(Ag.Entry.at(Op.run(rest, n), k)), Hi.names.stay(m, Op.run(rest, n), k, e2)) : St.In(_, i); term.ok(rest, n, k, i, (%Equal.sym(Maybe<&2, Bk.Def>, Ag.Def.at(Op.run(rest, n), k), Nm.Trie.get(Bk.Def, k, Mv.Move.defs(m, Op.run(rest, n))), Ag.def.stays(m, Op.run(rest, n), k, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, Op.run(rest, n))), k), Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), x2 => Ag.again.def(m, Op.run(rest, n), k, x2), e2))) : St.In(Eg.Def.names(_), i); u : St.In(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)), i)))))
    case Con{Op.Op.made{+s, +j}, +rest}:
      Hi.made.case(+st => St.In(Eg.Def.names(Ag.Def.at(st, k)), i) -> St.In(Eg.Entry.names(Ag.Entry.at(st, k)), i), s, j, Op.run(rest, n), x => term.ok(rest, n, k, i, x),
        +o => f => e => +x => By.bool.of(Sd.Name.is_eq(j, k), b2 => St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), k)), i), +e3 => (%Np.name.eq(j, k, e3) : St.In(Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), _)), i); %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Entry.names(Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), j)), Eg.Picked.names(Hi.New(o, j, Op.run(rest, n))), Hi.kept.names(o, s, j, Op.run(rest, n))) : St.In(_, i); new.out(o, j, Op.run(rest, n), i, By.maybe(Bk.Def, Ag.Def.at(Op.run(rest, n), j), +d2 => @u22: St.In(Eg.Def.names(d2), i) -> @f2: {Bui.Known.made(d2, Eg.Engine.known(Op.run(rest, n)), s) == Some{o} : Maybe<&2, Bui.Out>} -> St.In(Bui.Out.names(o), i), u22 => f2 => K.ff(St.In(Bui.Out.names(o), i), u22), +d02 => u22 => f2 => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Bui.Out.names(o), Scoped(d02, Eg.Engine.known(Op.run(rest, n))), made.names(d02, Eg.Engine.known(Op.run(rest, n)), s, o, f2)) : St.In(_, i); Di.direct(Bd.Def.names(d02), Bd.Known.ifaces(Eg.Engine.known(Op.run(rest, n))), i, u22)))((%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e3)) : St.In(Eg.Def.names(Ag.Def.at(Op.run(rest, n), _)), i); (%Hi.keep.defs(o, s, j, Op.run(rest, n)) : St.In(Eg.Def.names(Nm.Trie.get(Bk.Def, k, _)), i); x : St.In(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)), i)) : St.In(Eg.Def.names(Ag.Def.at(Op.run(rest, n), j)), i)))(f))), +e3 => (%Equal.sym(Maybe<&2, Eg.Entry>, Ag.Entry.at(Eg.Engine.keep(o, s, j, Op.run(rest, n)), k), Ag.Entry.at(Op.run(rest, n), k), Hi.kept.other(o, s, j, Op.run(rest, n), k, e3)) : St.In(Eg.Entry.names(_), i); term.ok(rest, n, k, i, (%Hi.keep.defs(o, s, j, Op.run(rest, n)) : St.In(Eg.Def.names(Nm.Trie.get(Bk.Def, k, _)), i); x : St.In(Eg.Def.names(Ag.Def.at(Op.run(rest, n), k)), i))))))(u)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => St.In(Eg.Def.names(Nm.Trie.get(Bk.Def, k, ds)), i) -> St.In(Eg.Entry.names(Nm.Trie.get(Eg.Entry, k, es)), i), Op.run(rest, n), pl, la, x => term.ok(rest, n, k, i, x))(u)

# What a primitive comes from
# ---------------------------

# k looks at each of the names js, or is it
def Seen.all(js: List<&2, List<&2, Word(8n)>>, -ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, -k: List<&2, Word(8n)>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k))

def seen.again(js: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +e: St.In(Ag.Again(m, st), k), +s: St.Sub(js, Eg.Prims.names(Mv.Move.defs(m, st), k))) -> Seen.all(js, Eg.Engine.lookers(Mv.Move.run(m, st)), k):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{Us.looks.here(Ag.Again(m, st), Mv.Move.defs(m, st), Eg.Engine.lookers(st), k, j, e, K.p2.fst(St.In(Eg.Prims.names(Mv.Move.defs(m, st), k), j), St.Sub(rest, Eg.Prims.names(Mv.Move.defs(m, st), k)), s)),
        seen.again(rest, m, st, k, e, K.p2.snd(St.In(Eg.Prims.names(Mv.Move.defs(m, st), k), j), St.Sub(rest, Eg.Prims.names(Mv.Move.defs(m, st), k)), s))}

def seen.keep(js: List<&2, List<&2, Word(8n)>>, +as: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, +s: Seen.all(js, ws, k)) -> Seen.all(js, Eg.Lookers.adds(as, ds, ws), k):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{Us.looks.keep(as, ds, ws, j, k, K.p2.fst({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k), s)), seen.keep(rest, as, ds, ws, k, K.p2.snd({Us.Seen(ws, j, k) == True{} : Bool}, Seen.all(rest, ws, k), s))}

def looked.stay(js: List<&2, List<&2, Word(8n)>>, +m: Mv.Move, +st: Eg.Engine, +k: List<&2, Word(8n)>, +o: St.Out(Ag.Again(m, st), k), +u: St.Sub(js, Eg.Prims.names(Eg.Engine.defs(st), k)), +s: Seen.all(js, Eg.Engine.lookers(st), k)) -> K.Same(Bk.Def, js, Eg.Engine.defs(st), Mv.Move.defs(m, st)):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{By.bool.of(Sd.Name.is_eq(j, k), b => @+s2: {Bool.or(b, Us.Reg(Eg.Engine.lookers(st), j, k)) == True{} : Bool} -> {Ag.Def.at(st, j) == Nm.Trie.get(Bk.Def, j, Mv.Move.defs(m, st)) : Maybe<&2, Bk.Def>}, +e => +s2 => Ag.def.stays(m, st, j, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, st)), j), Eg.Names.has(Ag.Again(m, st), k), x => (%Np.name.eq(j, k, e) : St.In(Ag.Again(m, st), _); Ag.again.def(m, st, j, x) : St.In(Ag.Again(m, st), k)), o)), +e => +s2 => Ag.def.stays(m, st, j, Ag.not.in(Eg.Names.has(Df.Ds(Ag.Found(m, st)), j), Eg.Names.has(Ag.Again(m, st), k), x => Ag.again.look(m, st, j, k, x, K.p2.fst(St.In(Eg.Prims.names(Eg.Engine.defs(st), k), j), St.Sub(rest, Eg.Prims.names(Eg.Engine.defs(st), k)), u), s2), o)))(K.p2.fst({Us.Seen(Eg.Engine.lookers(st), j, k) == True{} : Bool}, Seen.all(rest, Eg.Engine.lookers(st), k), s)),
        looked.stay(rest, m, st, k, o, K.p2.snd(St.In(Eg.Prims.names(Eg.Engine.defs(st), k), j), St.Sub(rest, Eg.Prims.names(Eg.Engine.defs(st), k)), u), K.p2.snd({Us.Seen(Eg.Engine.lookers(st), j, k) == True{} : Bool}, Seen.all(rest, Eg.Engine.lookers(st), k), s))}

# FACT: a def looks at the names that its answer comes from
def looks.ok(h: Op.Ops(), +n: Op.Seed, +k: List<&2, Word(8n)>) -> Seen.all(Eg.Prims.names(Eg.Engine.defs(Op.run(h, n)), k), Eg.Engine.lookers(Op.run(h, n)), k):
  match h:
    case Nil{}:
      Tuple{(%Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) : {Bool.or(_, Us.Reg(Nm.Trie.empty{}, k, k)) == True{} : Bool}; {==}), Unit{}}
    case Con{Op.Op.move{+m}, +rest}:
      By.bool.of(Eg.Names.has(Ag.Again(m, Op.run(rest, n)), k), b => Seen.all(Eg.Prims.names(Mv.Move.defs(m, Op.run(rest, n)), k), Eg.Engine.lookers(Mv.Move.run(m, Op.run(rest, n))), k), +e => seen.again(Eg.Prims.names(Mv.Move.defs(m, Op.run(rest, n)), k), m, Op.run(rest, n), k, e, St.sub.refl(Eg.Prims.names(Mv.Move.defs(m, Op.run(rest, n)), k))), +e => (%Pr.names.same(Eg.Engine.defs(Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), k, looked.stay(Eg.Prims.names(Eg.Engine.defs(Op.run(rest, n)), k), m, Op.run(rest, n), k, e, St.sub.refl(Eg.Prims.names(Eg.Engine.defs(Op.run(rest, n)), k)), looks.ok(rest, n, k))) : Seen.all(_, Eg.Engine.lookers(Mv.Move.run(m, Op.run(rest, n))), k); seen.keep(Eg.Prims.names(Eg.Engine.defs(Op.run(rest, n)), k), Ag.Again(m, Op.run(rest, n)), Mv.Move.defs(m, Op.run(rest, n)), Eg.Engine.lookers(Op.run(rest, n)), k, looks.ok(rest, n, k))))
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = looks.ok(rest, n, k)
      Hi.made.rest(rt => ds => kn => ws => Seen.all(Eg.Prims.names(ds, k), ws, k), s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => Seen.all(Eg.Prims.names(ds, k), ws, k), Op.run(rest, n), pl, la, looks.ok(rest, n, k))
