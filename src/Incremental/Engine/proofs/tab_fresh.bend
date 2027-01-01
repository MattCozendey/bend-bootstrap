# The engine: it makes what a fresh compile of its book makes
# ===========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/shared/proofs/known.bend as Kn
import ./tables.bend as Tb
import ./prims.bend as Pr
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_objects.bend as Oj
import ./tab_books.bend as Bo
import ./tab_types.bend as Ty
import ../../../Targets/shared/walk.bend as Wk
import ../core.bend as Co
import ../../../Compiler/shared.bend as Cfg

# what the engine knows, with the fuel f
def Held(-R: Data, -O: Data, -L: Data, f: Nat, +st: Co.Engine<R, O, L>) -> Bd.Known:
  Bd.Known{f, Ag.Sigs(R, O, L, st), Ag.Ifs(R, O, L, st), Bd.Known.found(Co.Engine.known(R, O, L, st))}

# what our solver says of the book ds
def Fd(~lim: Cfg.Limits, +ds: List<&2, Bk.Def>) -> Bool:
  Bd.Known.found(Bd.Known.of(~lim, 0n, ds))

# Name by name
# ------------

def def.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h), +k: List<&2, Word(8n)>) -> {Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  Equal.trans(Maybe<&2, Bk.Def>, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(TO, TL, h))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Bo.book.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k),
    Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(TO, TL, h))), Bo.same.get(ds, Op.book(TO, TL, h), k, e)))

def sig.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) : Maybe<&2, Nv.Sig>}:
  %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Co.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Tb.sigs.fresh(ds, k)) : {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == _ : Maybe<&2, Nv.Sig>}
  %def.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, k) : {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Co.Sig.of(_) : Maybe<&2, Nv.Sig>}
  Hi.sigs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k)

def defs.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> K.Same(Bk.Def, xs, Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Defs.of(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{def.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, j), defs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, ds, e)}

def sigs.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> K.Same(Nv.Sig, xs, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nv.Sigs.of(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{sig.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, j), sigs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, ds, e)}

def iface.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h), +k: List<&2, Word(8n)>) ->
  {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~lim, ds, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))) : Maybe<&2, Bd.Iface>}:
  %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~lim, ds, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))), Co.Iface.of(~lim, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Tb.ifs.fresh(~lim, ds, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), k)) :
    {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == _ : Maybe<&2, Bd.Iface>}
  %def.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, k) : {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Co.Iface.of(~lim, _, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)) : Maybe<&2, Bd.Iface>}
  Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Oj.ifs.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k),
    Equal.trans(Maybe<&2, Bd.Iface>, Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Fd(~lim, ds), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)),
      Equal.cong(Bool, Maybe<&2, Bd.Iface>, x => Co.Iface.of(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), x, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Fd(~lim, ds), Ty.found.fresh(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, 0n, ds, e)),
      Oj.iface.local(~lim, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), k, Hi.named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k), Fd(~lim, ds), Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nv.Sigs.of(ds), Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Defs.of(ds), sigs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Def.names(Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k)), h, n, ds, e), Pr.at.same(Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Defs.of(ds), k, defs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Co.Prims.names(Co.Engine.defs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), k), h, n, ds, e)))))

def ifs.all(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> K.Same(Bd.Iface, xs, Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Defs.ifaces(~lim, ds, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{iface.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, j), ifs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, h, n, ds, e)}

# Objects
# -------

def made.if(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +f: Nat, +s: Nt.Side, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> {Wk.Known.made(~lim, ~TO, ~mk, d, Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s) == Wk.Known.made(~lim, ~TO, ~mk, d, Op.Fresh(~lim, f, ds), s) : Maybe<&2, Wk.Out<TO>>}:
  match d:
    case Some{+d0}:
      Oj.made.local(~lim, ~TO, ~mk, Some{d0}, k, nm, Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nv.Sigs.of(ds), Bd.Defs.ifaces(~lim, ds, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Op.Fresh(~lim, f, ds)), s, Wk.Known.out(~lim, ~TO, ~mk, Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, d0), {==}, sigs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Bd.Def.names(d0), h, n, ds, e), ifs.all(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Wk.Out.names(TO, Wk.Known.out(~lim, ~TO, ~mk, Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s, d0)), h, n, ds, e), iface.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, k), Ty.found.fresh(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, f, ds, e))
    case None{}:
      {==}

# FACT: with the same fuel, the engine and a fresh compile make the same object of
# each side of each def
def made.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +f: Nat, +s: Nt.Side, +k: List<&2, Word(8n)>, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) ->
  {Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s) == Wk.Known.made(~lim, ~TO, ~mk, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(~lim, f, ds), s) : Maybe<&2, Wk.Out<TO>>}:
  %def.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, k) : {Wk.Known.made(~lim, ~TO, ~mk, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), s) == Wk.Known.made(~lim, ~TO, ~mk, _, Op.Fresh(~lim, f, ds), s) : Maybe<&2, Wk.Out<TO>>}
  made.if(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, Ag.Def.at(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n), k), k, Hi.named.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, k), f, s, h, n, ds, e)

# FACT: and the same functions that start the program
def start.same(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +f: Nat, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>, +ds: List<&2, Bk.Def>, +e: Op.Same(TO, TL, ds, h)) -> {Bd.Start.funs(Held(TR, TO, TL, f, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Bd.Start.funs(Op.Fresh(~lim, f, ds)) : List<&2, Nt.Fun>}:
  Kn.start.same(f, Ag.Sigs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Nv.Sigs.of(ds), Ag.Ifs(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)), Bd.Defs.ifaces(~lim, ds, Fd(~lim, ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))), Bd.Known.found(Op.Fresh(~lim, f, ds)), sig.same(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n, ds, e, Pg.Program.name.main()))

# Fuel and runtime
# ----------------

# FACT: the engine has the fuel that it was opened with
def fuel.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>) -> {Bd.Known.fuel(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n))) == Op.Seed.fuel(TR, n) : Nat}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      fuel.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = fuel.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => {Bd.Known.fuel(kn) == Op.Seed.fuel(TR, n) : Nat}, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => {Bd.Known.fuel(kn) == Op.Seed.fuel(TR, n) : Nat}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, fuel.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))

# FACT: and the object of the runtime
def runtime.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Op.Ops(TO, TL), +n: Op.Seed<TR>) -> {Co.Engine.runtime(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Op.Seed.runtime(TR, n) : TR}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      runtime.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = runtime.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n)
      Hi.made.rest(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, rt => ds => kn => ws => {rt == Op.Seed.runtime(TR, n) : TR}, s, j, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(TR, TO, TL, rt => ds => kn => es => us => ws => {rt == Op.Seed.runtime(TR, n) : TR}, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), pl, la, runtime.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))

# so what it knows is this
def held.ok(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, +h: Op.Ops(TO, TL), +n: Op.Seed<TR>) -> {Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Held(TR, TO, TL, Op.Seed.fuel(TR, n), Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) : Bd.Known}:
  %fuel.ok(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n) : {Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) == Held(TR, TO, TL, _, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)) : Bd.Known}
  Oj.known.eta(Co.Engine.known(TR, TO, TL, Op.run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, h, n)))

def plain.eta(kn: Bd.Known) -> {Bd.Known.plain(kn) == Bd.Known{0n, Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _, _}:
      {==}
