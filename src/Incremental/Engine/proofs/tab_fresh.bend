# The engine: it makes what a fresh compile of its book makes
# ===========================================================

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Targets/Wasm/Build/proofs/known.bend as Kn
import ../impl.bend as Eg
import ./tables.bend as Tb
import ./prims.bend as Pr
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_objects.bend as Oj
import ./tab_books.bend as Bo
import ./tab_types.bend as Ty
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../core.bend as Co

# what the engine knows, with the fuel f
def Held(f: Nat, +st: Eg.Engine) -> Bd.Known:
  Bd.Known{f, Ag.Sigs(st), Ag.Ifs(st), Bd.Known.found(Eg.Engine.known(st))}

# what our solver says of the book ds
def Fd(+ds: List<&2, Bk.Def>) -> Bool:
  Bd.Known.found(Bd.Known.of(~Tune.limits(), 0n, ds))

# Name by name
# ------------

def def.same(+h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +k: List<&2, Word(8n)>) -> {Ag.Def.at(Op.run(h, n), k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  Equal.trans(Maybe<&2, Bk.Def>, Ag.Def.at(Op.run(h, n), k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(h))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Bo.book.ok(h, n, k),
    Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(h))), Bo.same.get(ds, Op.book(h), k, e)))

def sig.same(+h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Op.run(h, n))) == Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) : Maybe<&2, Nv.Sig>}:
  %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Co.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Tb.sigs.fresh(ds, k)) : {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Op.run(h, n))) == _ : Maybe<&2, Nv.Sig>}
  %def.same(h, n, ds, e, k) : {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Op.run(h, n))) == Co.Sig.of(_) : Maybe<&2, Nv.Sig>}
  Hi.sigs.ok(h, n, k)

def defs.all(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> K.Same(Bk.Def, xs, Eg.Engine.defs(Op.run(h, n)), Bd.Defs.of(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{def.same(h, n, ds, e, j), defs.all(rest, h, n, ds, e)}

def sigs.all(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> K.Same(Nv.Sig, xs, Ag.Sigs(Op.run(h, n)), Nv.Sigs.of(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{sig.same(h, n, ds, e, j), sigs.all(rest, h, n, ds, e)}

def iface.same(+h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +k: List<&2, Word(8n)>) ->
  {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))) == Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~Tune.limits(), ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))) : Maybe<&2, Bd.Iface>}:
  %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(~Tune.limits(), ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))), Co.Iface.of(~Tune.limits(), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Tb.ifs.fresh(~Tune.limits(), ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds), k)) :
    {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))) == _ : Maybe<&2, Bd.Iface>}
  %def.same(h, n, ds, e, k) : {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))) == Co.Iface.of(~Tune.limits(), _, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)) : Maybe<&2, Bd.Iface>}
  Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Op.run(h, n), k), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Op.run(h, n), k), Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Oj.ifs.ok(h, n, k),
    Equal.trans(Maybe<&2, Bd.Iface>, Co.Iface.of(~Tune.limits(), Ag.Def.at(Op.run(h, n), k), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Op.run(h, n), k), Fd(ds), Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Co.Iface.of(~Tune.limits(), Ag.Def.at(Op.run(h, n), k), Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)),
      Equal.cong(Bool, Maybe<&2, Bd.Iface>, x => Co.Iface.of(~Tune.limits(), Ag.Def.at(Op.run(h, n), k), x, Ag.Sigs(Op.run(h, n)), Eg.Engine.defs(Op.run(h, n))), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Fd(ds), Ty.found.fresh(h, n, 0n, ds, e)),
      Oj.iface.local(Ag.Def.at(Op.run(h, n), k), k, Hi.named.ok(h, n, k), Fd(ds), Ag.Sigs(Op.run(h, n)), Nv.Sigs.of(ds), Eg.Engine.defs(Op.run(h, n)), Bd.Defs.of(ds), sigs.all(Co.Def.names(Ag.Def.at(Op.run(h, n), k)), h, n, ds, e),
        Pr.at.same(Eg.Engine.defs(Op.run(h, n)), Bd.Defs.of(ds), k, defs.all(Eg.Prims.names(Eg.Engine.defs(Op.run(h, n)), k), h, n, ds, e)))))

def ifs.all(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> K.Same(Bd.Iface, xs, Ag.Ifs(Op.run(h, n)), Bd.Defs.ifaces(~Tune.limits(), ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{iface.same(h, n, ds, e, j), ifs.all(rest, h, n, ds, e)}

# Objects
# -------

def made.if(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +f: Nat, +s: Nt.Side, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Bui.Known.made(d, Held(f, Op.run(h, n)), s) == Bui.Known.made(d, Op.Fresh(f, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  match d:
    case Some{+d0}:
      Oj.made.local(Some{d0}, k, nm, Held(f, Op.run(h, n)), Nv.Sigs.of(ds), Bd.Defs.ifaces(~Tune.limits(), ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Op.Fresh(f, ds)), s, Bui.Known.out(Held(f, Op.run(h, n)), s, d0), {==},
        sigs.all(Bd.Def.names(d0), h, n, ds, e), ifs.all(Wk.Out.names(Ob.Obj, Bui.Known.out(Held(f, Op.run(h, n)), s, d0)), h, n, ds, e), iface.same(h, n, ds, e, k), Ty.found.fresh(h, n, f, ds, e))
    case None{}:
      {==}

# FACT: with the same fuel, the engine and a fresh compile make the same object of
# each side of each def
def made.same(+f: Nat, +s: Nt.Side, +k: List<&2, Word(8n)>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) ->
  {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Held(f, Op.run(h, n)), s) == Bui.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Op.Fresh(f, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}:
  %def.same(h, n, ds, e, k) : {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Held(f, Op.run(h, n)), s) == Bui.Known.made(_, Op.Fresh(f, ds), s) : Maybe<&2, Wk.Out<Ob.Obj>>}
  made.if(Ag.Def.at(Op.run(h, n), k), k, Hi.named.ok(h, n, k), f, s, h, n, ds, e)

# FACT: and the same functions that start the program
def start.same(+f: Nat, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> {Bd.Start.funs(Held(f, Op.run(h, n))) == Bd.Start.funs(Op.Fresh(f, ds)) : List<&2, Nt.Fun>}:
  Kn.start.same(f, Ag.Sigs(Op.run(h, n)), Nv.Sigs.of(ds), Ag.Ifs(Op.run(h, n)), Bd.Defs.ifaces(~Tune.limits(), ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Eg.Engine.known(Op.run(h, n))), Bd.Known.found(Op.Fresh(f, ds)), sig.same(h, n, ds, e, Pg.Program.name.main()))

# Fuel and runtime
# ----------------

# FACT: the engine has the fuel that it was opened with
def fuel.ok(h: Op.Ops(), +n: Op.Seed) -> {Bd.Known.fuel(Eg.Engine.known(Op.run(h, n))) == Op.Seed.fuel(n) : Nat}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      fuel.ok(rest, n)
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = fuel.ok(rest, n)
      Hi.made.rest(rt => ds => kn => ws => {Bd.Known.fuel(kn) == Op.Seed.fuel(n) : Nat}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => {Bd.Known.fuel(kn) == Op.Seed.fuel(n) : Nat}, Op.run(rest, n), pl, la, fuel.ok(rest, n))

# FACT: and the object of the runtime
def runtime.ok(h: Op.Ops(), +n: Op.Seed) -> {Eg.Engine.runtime(Op.run(h, n)) == Op.Seed.runtime(n) : Ob.Obj}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{+m}, +rest}:
      runtime.ok(rest, n)
    case Con{Op.Op.made{+s, +j}, +rest}:
      +ih = runtime.ok(rest, n)
      Hi.made.rest(rt => ds => kn => ws => {rt == Op.Seed.runtime(n) : Ob.Obj}, s, j, Op.run(rest, n), ih)
    case Con{Op.Op.last{+pl, +la}, +rest}:
      Hi.last.case(rt => ds => kn => es => us => ws => {rt == Op.Seed.runtime(n) : Ob.Obj}, Op.run(rest, n), pl, la, runtime.ok(rest, n))

# so what it knows is this
def held.ok(+h: Op.Ops(), +n: Op.Seed) -> {Eg.Engine.known(Op.run(h, n)) == Held(Op.Seed.fuel(n), Op.run(h, n)) : Bd.Known}:
  %fuel.ok(h, n) : {Eg.Engine.known(Op.run(h, n)) == Held(_, Op.run(h, n)) : Bd.Known}
  Oj.known.eta(Eg.Engine.known(Op.run(h, n)))

def plain.eta(kn: Bd.Known) -> {Bd.Known.plain(kn) == Bd.Known{0n, Bd.Known.sigs(kn), Bd.Known.ifaces(kn), Bd.Known.found(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _, _}:
      {==}
