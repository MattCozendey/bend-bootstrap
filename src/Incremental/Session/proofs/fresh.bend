# The engine: it makes what a fresh compile of its book makes
# ===========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Build/proofs/known.bend as Kn
import ../impl.bend as Eg
import ../spec.bend as Sp
import ./sets.bend as St
import ./moves.bend as Mv
import ./tables.bend as Tb
import ./prims.bend as Pr
import ./again.bend as Ag
import ./history.bend as Hi
import ./names.bend as Na
import ./objects.bend as Oj
import ./books.bend as Bo

# ds is the book of the history h, in some order
def Same(+ds: List<&2, Bk.Def>, +h: List<&2, Hi.Op>) -> Data:
  Sp.Books.same(ds, Bo.book(h))

# what a fresh compile of ds knows, with the fuel f
def Fresh(f: Nat, +ds: List<&2, Bk.Def>) -> Bd.Known:
  Bd.Known{f, Nv.Sigs.of(ds), Bd.Defs.ifaces(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds))}

# what the engine knows, with the fuel f
def Held(f: Nat, +st: Eg.Engine) -> Bd.Known:
  Bd.Known{f, Ag.Sigs(st), Ag.Ifs(st)}

# Name by name
# ------------

def def.same(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h), +k: List<&2, Word(8n)>) -> {Ag.Def.at(Hi.run(h, n), k) == Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) : Maybe<&2, Bk.Def>}:
  Equal.trans(Maybe<&2, Bk.Def>, Ag.Def.at(Hi.run(h, n), k), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Bo.book(h))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Bo.book.ok(h, n, k),
    Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Bo.book(h))), Bo.same.get(ds, Bo.book(h), k, e)))

def sig.same(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Hi.run(h, n))) == Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)) : Maybe<&2, Nv.Sig>}:
  %Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Eg.Sig.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Tb.sigs.fresh(ds, k)) : {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Hi.run(h, n))) == _ : Maybe<&2, Nv.Sig>}
  %def.same(h, n, ds, e, k) : {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Hi.run(h, n))) == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
  Hi.sigs.ok(h, n, k)

def defs.all(xs: List<&2, List<&2, Word(8n)>>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h)) -> K.Same(Bk.Def, xs, Eg.Engine.defs(Hi.run(h, n)), Bd.Defs.of(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{def.same(h, n, ds, e, j), defs.all(rest, h, n, ds, e)}

def sigs.all(xs: List<&2, List<&2, Word(8n)>>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h)) -> K.Same(Nv.Sig, xs, Ag.Sigs(Hi.run(h, n)), Nv.Sigs.of(ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{sig.same(h, n, ds, e, j), sigs.all(rest, h, n, ds, e)}

def iface.same(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h), +k: List<&2, Word(8n)>) ->
  {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Hi.run(h, n))) == Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds))) : Maybe<&2, Bd.Iface>}:
  %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds))), Eg.Iface.of(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Tb.ifs.fresh(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds), k)) :
    {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Hi.run(h, n))) == _ : Maybe<&2, Bd.Iface>}
  %def.same(h, n, ds, e, k) : {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Hi.run(h, n))) == Eg.Iface.of(_, Nv.Sigs.of(ds), Bd.Defs.of(ds)) : Maybe<&2, Bd.Iface>}
  Equal.trans(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Hi.run(h, n))), Eg.Iface.of(Ag.Def.at(Hi.run(h, n), k), Ag.Sigs(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n))), Eg.Iface.of(Ag.Def.at(Hi.run(h, n), k), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Oj.ifs.ok(h, n, k),
    Oj.iface.local(Ag.Def.at(Hi.run(h, n), k), k, Hi.named.ok(h, n, k), Ag.Sigs(Hi.run(h, n)), Nv.Sigs.of(ds), Eg.Engine.defs(Hi.run(h, n)), Bd.Defs.of(ds), sigs.all(Eg.Def.names(Ag.Def.at(Hi.run(h, n), k)), h, n, ds, e),
      Pr.at.same(Eg.Engine.defs(Hi.run(h, n)), Bd.Defs.of(ds), k, defs.all(Eg.Prims.names(Eg.Engine.defs(Hi.run(h, n)), k), h, n, ds, e))))

def ifs.all(xs: List<&2, List<&2, Word(8n)>>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h)) -> K.Same(Bd.Iface, xs, Ag.Ifs(Hi.run(h, n)), Bd.Defs.ifaces(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{iface.same(h, n, ds, e, j), ifs.all(rest, h, n, ds, e)}

# Objects
# -------

def made.if(d: Maybe<&2, Bk.Def>, +k: List<&2, Word(8n)>, +nm: Hi.Named(d, k), +f: Nat, +s: Nt.Side, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h)) -> {Bd.Known.made(d, Held(f, Hi.run(h, n)), s) == Bd.Known.made(d, Fresh(f, ds), s) : Maybe<&2, Bd.Out>}:
  match d:
    case Some{+d0}:
      Oj.made.local(Some{d0}, k, nm, Held(f, Hi.run(h, n)), Nv.Sigs.of(ds), Bd.Defs.ifaces(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds)), s, Bd.Known.out(Held(f, Hi.run(h, n)), s, d0), {==},
        sigs.all(Bd.Def.names(d0), h, n, ds, e), ifs.all(Bd.Out.names(Bd.Known.out(Held(f, Hi.run(h, n)), s, d0)), h, n, ds, e), iface.same(h, n, ds, e, k))
    case None{}:
      {==}

# FACT: with the same fuel, the engine and a fresh compile make the same object of
# each side of each def
def made.same(+f: Nat, +s: Nt.Side, +k: List<&2, Word(8n)>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h)) ->
  {Bd.Known.made(Ag.Def.at(Hi.run(h, n), k), Held(f, Hi.run(h, n)), s) == Bd.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Fresh(f, ds), s) : Maybe<&2, Bd.Out>}:
  %def.same(h, n, ds, e, k) : {Bd.Known.made(Ag.Def.at(Hi.run(h, n), k), Held(f, Hi.run(h, n)), s) == Bd.Known.made(_, Fresh(f, ds), s) : Maybe<&2, Bd.Out>}
  made.if(Ag.Def.at(Hi.run(h, n), k), k, Hi.named.ok(h, n, k), f, s, h, n, ds, e)

# FACT: and the same functions that start the program
def start.same(+f: Nat, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Same(ds, h)) -> {Bd.Start.funs(Held(f, Hi.run(h, n))) == Bd.Start.funs(Fresh(f, ds)) : List<&2, Nt.Fun>}:
  Kn.start.same(f, Ag.Sigs(Hi.run(h, n)), Nv.Sigs.of(ds), Ag.Ifs(Hi.run(h, n)), Bd.Defs.ifaces(ds, Nv.Sigs.of(ds), Bd.Defs.of(ds)), sig.same(h, n, ds, e, Pg.Program.name.main()),
    ifs.all(Bd.Scope.names(Bd.Scope.of([Pg.Program.name.main()], Ag.Ifs(Hi.run(h, n)))), h, n, ds, e))

# Fuel and runtime
# ----------------

# FACT: the engine has the fuel that it was opened with
def fuel.ok(h: List<&2, Hi.Op>, +n: Hi.Seed) -> {Bd.Known.fuel(Eg.Engine.known(Hi.run(h, n))) == Hi.Seed.fuel(n) : Nat}:
  match h:
    case Nil{}:
      {==}
    case Con{Hi.Op.move{+m}, +rest}:
      fuel.ok(rest, n)
    case Con{Hi.Op.made{+s, +j}, +rest}:
      +ih = fuel.ok(rest, n)
      Hi.made.case(st => {Bd.Known.fuel(Eg.Engine.known(st)) == Hi.Seed.fuel(n) : Nat}, s, j, Hi.run(rest, n), ih, +o => f => e => ih)
    case Con{Hi.Op.linked{_}, +rest}:
      fuel.ok(rest, n)

# FACT: and the object of the runtime
def runtime.ok(h: List<&2, Hi.Op>, +n: Hi.Seed) -> {Eg.Engine.runtime(Hi.run(h, n)) == Hi.Seed.runtime(n) : Ob.Obj}:
  match h:
    case Nil{}:
      {==}
    case Con{Hi.Op.move{+m}, +rest}:
      runtime.ok(rest, n)
    case Con{Hi.Op.made{+s, +j}, +rest}:
      +ih = runtime.ok(rest, n)
      Hi.made.case(st => {Eg.Engine.runtime(st) == Hi.Seed.runtime(n) : Ob.Obj}, s, j, Hi.run(rest, n), ih, +o => f => e => ih)
    case Con{Hi.Op.linked{_}, +rest}:
      runtime.ok(rest, n)

# so what it knows is this
def held.ok(+h: List<&2, Hi.Op>, +n: Hi.Seed) -> {Eg.Engine.known(Hi.run(h, n)) == Held(Hi.Seed.fuel(n), Hi.run(h, n)) : Bd.Known}:
  %fuel.ok(h, n) : {Eg.Engine.known(Hi.run(h, n)) == Held(_, Hi.run(h, n)) : Bd.Known}
  Oj.known.eta(Eg.Engine.known(Hi.run(h, n)))

def plain.eta(kn: Bd.Known) -> {Bd.Known.plain(kn) == Bd.Known{0n, Bd.Known.sigs(kn), Bd.Known.ifaces(kn)} : Bd.Known}:
  match kn:
    case Bd.Known{_, _, _}:
      {==}
