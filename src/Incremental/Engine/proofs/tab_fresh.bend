# The engine: it makes what a fresh compile of its book makes
# ===========================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/Wasm/Build/proofs/known.bend as Kn
import ../impl.bend as Eg
import ./tables.bend as Tb
import ./prims.bend as Pr
import ./again.bend as Ag
import ./ops.bend as Op
import ./tab_history.bend as Hi
import ./tab_objects.bend as Oj
import ./tab_books.bend as Bo
import ./tab_types.bend as Ty
import ../../../Compiler/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/split.bend as By
import ../../../Compiler/Build/proofs/code.bend as Cod
import ../../../Compiler/Select/impl.bend as Imp
import ../../../Compiler/Flat/impl.bend as Imp2
import ../../../Compiler/Runtime/impl.bend as Imp3
import ../../../Compiler/Code/impl.bend as Imp4
import ../../../Shared/shared.bend as Sha
import ../spec.bend as Spe
import ../../../Eval/impl.bend as Imp5
import ../../../Compiler/Drive/proofs/terms.bend as Te
import ../../../Compiler/Naive/proofs/terms.bend as Te2

# what the engine knows, with the fuel f
def Held(f: Nat, +st: Eg.Engine) -> Bd.Known:
  Bd.Known{f, Ag.Sigs(st), Ag.Ifs(st), Bd.Known.found(Eg.Engine.known(st))}

# what our solver says of the book ds
def Fd(+ds: List<&2, Bk.Def>) -> Bool:
  Bd.Known.found(Bd.Known.of(0n, ds))

# Name by name
# ------------

def def.same(+h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +k: List<&2, Word(8n)>) -> {Ag.Def.at(Op.run(h, n), k) == Te.get.of(k, ds) : Maybe<&2, Bk.Def>}:
  -t4 = Te.get.of(k, ds)
  -t3 = Bo.got.core(Imp5.Book.get(ds, k))
  +t2 = Spe.Book.names(Op.book(h), Nil{})
  -t1 = Nm.Trie.get(Bk.Def, k, Bd.Defs.of(Op.book(h)))
  %Equal.sym(Maybe<&2, Bk.Def>, t4, t1, By.bool.of(Sha.Names.has(Spe.Book.names(ds, t2), k), b => {t4 == t1 : Maybe<&2, Bk.Def>}, +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, t4, t3, Bo.got.ok(ds, k)) : {_ == t1 : Maybe<&2, Bk.Def>}; %Equal.sym(Maybe<&2, Bk.Def>, t1, Bo.got.core(Imp5.Book.get(Op.book(h), k)), Bo.got.ok(Op.book(h), k)) : {t3 == _ : Maybe<&2, Bk.Def>}; (%Bo.agree.at(Spe.Book.names(ds, t2), ds, Op.book(h), k, e2, e) : {t3 == Bo.got.core(_) : Maybe<&2, Bk.Def>}; {==})), +e2 => (%Equal.sym(Maybe<&2, Bk.Def>, t1, None{}, Bo.none.get(Op.book(h), Nil{}, k, Bo.none.after(ds, t2, k, e2))) : {t4 == _ : Maybe<&2, Bk.Def>}; Bo.none.get(ds, t2, k, e2)))) : {Ag.Def.at(Op.run(h, n), k) == _ : Maybe<&2, Bk.Def>}
  Bo.book.ok(h, n, k)

def sig.same(+h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Op.run(h, n))) == Te2.get.of(k, ds) : Maybe<&2, Nv.Sig>}:
  -t1 = Nm.Trie.get(Nv.Sig, k, Ag.Sigs(Op.run(h, n)))
  %Equal.sym(Maybe<&2, Nv.Sig>, Te2.get.of(k, ds), Eg.Sig.of(Te.get.of(k, ds)), Tb.sigs.fresh(ds, k)) : {t1 == _ : Maybe<&2, Nv.Sig>}
  %def.same(h, n, ds, e, k) : {t1 == Eg.Sig.of(_) : Maybe<&2, Nv.Sig>}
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
  {Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n))) == Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))) : Maybe<&2, Bd.Iface>}:
  +t5 = Ag.Def.at(Op.run(h, n), k)
  +t4 = Nv.Sigs.of(ds)
  +t3 = Bd.Defs.of(ds)
  +t2 = Eg.Engine.defs(Op.run(h, n))
  -t1 = Nm.Trie.get(Bd.Iface, k, Ag.Ifs(Op.run(h, n)))
  %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(ds, Fd(ds), t4, t3)), Eg.Iface.of(Te.get.of(k, ds), Fd(ds), t4, t3), Tb.ifs.fresh(ds, Fd(ds), t4, t3, k)) :
    {t1 == _ : Maybe<&2, Bd.Iface>}
  %def.same(h, n, ds, e, k) : {t1 == Eg.Iface.of(_, Fd(ds), t4, t3) : Maybe<&2, Bd.Iface>}
  %Oj.iface.local(t5, k, Hi.named.ok(h, n, k), Fd(ds), Ag.Sigs(Op.run(h, n)), t4, t2, t3, sigs.all(Eg.Def.names(t5), h, n, ds, e),
        Pr.at.same(t2, t3, k, defs.all(Eg.Prims.names(t2, k), h, n, ds, e))) : {t1 == _ : Maybe<&2, Bd.Iface>}
  %Ty.found.fresh(h, n, 0n, ds, e) : {t1 == Eg.Iface.of(t5, _, Ag.Sigs(Op.run(h, n)), t2) : Maybe<&2, Bd.Iface>}
  Oj.ifs.ok(h, n, k)

def ifs.all(xs: List<&2, List<&2, Word(8n)>>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) -> K.Same(Bd.Iface, xs, Ag.Ifs(Op.run(h, n)), Bd.Defs.ifaces(ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      Tuple{iface.same(h, n, ds, e, j), ifs.all(rest, h, n, ds, e)}

# FACT: with the same fuel, the engine and a fresh compile make the same object of
# each side of each def
def made.same(+f: Nat, +s: Nt.Side, +k: List<&2, Word(8n)>, +h: Op.Ops(), +n: Op.Seed, +ds: List<&2, Bk.Def>, +e: Op.Same(ds, h)) ->
  {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), Held(f, Op.run(h, n)), s) == Bui.Known.made(Te.get.of(k, ds), Op.Fresh(f, ds), s) : Maybe<&2, Bui.Out>}:
  +t1 = Held(f, Op.run(h, n))
  %def.same(h, n, ds, e, k) : {Bui.Known.made(Ag.Def.at(Op.run(h, n), k), t1, s) == Bui.Known.made(_, Op.Fresh(f, ds), s) : Maybe<&2, Bui.Out>}
  By.maybe(Bk.Def, Ag.Def.at(Op.run(h, n), k), d => @+nm: Hi.Named(d, k) -> {Bui.Known.made(d, t1, s) == Bui.Known.made(d, Op.Fresh(f, ds), s) : Maybe<&2, Bui.Out>}, +nm => {==}, +d0 => nm => Oj.made.local(Some{d0}, k, nm, t1, Nv.Sigs.of(ds), Bd.Defs.ifaces(ds, Fd(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds)), Bd.Known.found(Op.Fresh(f, ds)), s, Bui.Known.out(t1, s, d0), {==}, sigs.all(Bd.Def.names(d0), h, n, ds, e), ifs.all(Bui.Out.names(Bui.Known.out(t1, s, d0)), h, n, ds, e), iface.same(h, n, ds, e, k), Ty.found.fresh(h, n, f, ds, e)))(Hi.named.ok(h, n, k))

# Fuel and runtime
# ----------------

# FACT: the engine has the fuel that it was opened with
def fuel.ok(h: Op.Ops(), +n: Op.Seed) -> {Bd.Known.fuel(Eg.Engine.known(Op.run(h, n))) == Op.Seed.fuel(n) : Nat}:
  match h:
    case Nil{}:
      {==}
    case Con{Op.Op.move{_}, +rest}:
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
    case Con{Op.Op.move{_}, +rest}:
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
