# The engine: a compile gives the bytes of a fresh one
# ====================================================
#
# The checker compares two walks as they are written, or else it runs them. So each
# def of Build is unfolded in a fact about variables, on which no walk can run.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../impl.bend as Inc
import ../impl.bend as Eg
import ../spec.bend as Sp
import ./moves.bend as Mv
import ./again.bend as Ag
import ./history.bend as Hi
import ./books.bend as Bo
import ./fresh.bend as Fr
import ./walk.bend as Wk

# Programs
# --------

# the walk over the program that starts with the functions fs
def Prog.engine(rt: Ob.Obj, +fs: List<&2, Nt.Fun>, st: Eg.Engine) -> Bd.Walk<Eg.Engine>:
  Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, 32n, Bd.Walk{Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), Lk.Linker.start(rt, fs), st})

def Prog.book(rt: Ob.Obj, +fs: List<&2, Nt.Fun>, b: Bd.Book) -> Bd.Walk<Bd.Book>:
  Bd.Walk.go(~Bd.Book, ~Bd.Book.get, 32n, Bd.Walk{Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), Lk.Linker.start(rt, fs), b})

def engine.unfold(+rt: Ob.Obj, +kn: Bd.Known, +st: Eg.Engine) -> {Bd.Program.walk(~Eg.Engine, ~Eg.Engine.get, rt, kn, st) == Prog.engine(rt, Bd.Start.funs(kn), st) : Bd.Walk<Eg.Engine>}:
  {==}

def book.unfold(+rt: Ob.Obj, +kn: Bd.Known, +b: Bd.Book) -> {Bd.Program.walk(~Bd.Book, ~Bd.Book.get, rt, kn, b) == Prog.book(rt, Bd.Start.funs(kn), b) : Bd.Walk<Bd.Book>}:
  {==}

def start.funs(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) -> {Bd.Start.funs(Eg.Engine.known(Hi.run(h, n))) == Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)) : List<&2, Nt.Fun>}:
  %Equal.sym(Bd.Known, Eg.Engine.known(Hi.run(h, n)), Fr.Held(Hi.Seed.fuel(n), Hi.run(h, n)), Fr.held.ok(h, n)) : {Bd.Start.funs(_) == Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)) : List<&2, Nt.Fun>}
  Fr.start.same(Hi.Seed.fuel(n), h, n, ds, e)

# the walks from the same functions
def prog.rel(+rt: Ob.Obj, +fs: List<&2, Nt.Fun>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) -> Wk.Rel(Prog.engine(rt, fs, Hi.run(h, n)), Prog.book(rt, fs, Wk.Fresh.book(Hi.Seed.fuel(n), ds)), n, Wk.Fresh.book(Hi.Seed.fuel(n), ds), Bo.book(h)):
  Wk.go.rel(32n, Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), Lk.Linker.start(rt, fs), h, n, ds, Bo.book(h), e, {==})

def prog.two(+rt: Ob.Obj, +fs: List<&2, Nt.Fun>, +h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) -> Wk.Two(Prog.book(rt, fs, Wk.Plain.book(Hi.run(h, n))), Prog.book(rt, fs, Wk.Fresh.book(0n, ds)), Wk.Plain.book(Hi.run(h, n)), Wk.Fresh.book(0n, ds)):
  Wk.two.go(32n, Ob.Obj.homes(Ob.Obj.of(fs), Nil{}), Lk.Linker.start(rt, fs), h, n, ds, e)

# FACT: the engine and a fresh compile walk over the same program
def program.rel(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) ->
  Wk.Rel(Prog.engine(Eg.Engine.runtime(Hi.run(h, n)), Bd.Start.funs(Eg.Engine.known(Hi.run(h, n))), Hi.run(h, n)), Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), Wk.Fresh.book(Hi.Seed.fuel(n), ds)), n, Wk.Fresh.book(Hi.Seed.fuel(n), ds), Bo.book(h)):
  %Equal.sym(Ob.Obj, Eg.Engine.runtime(Hi.run(h, n)), Hi.Seed.runtime(n), Fr.runtime.ok(h, n)) : Wk.Rel(Prog.engine(_, Bd.Start.funs(Eg.Engine.known(Hi.run(h, n))), Hi.run(h, n)), Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), Wk.Fresh.book(Hi.Seed.fuel(n), ds)), n, Wk.Fresh.book(Hi.Seed.fuel(n), ds), Bo.book(h))
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(Eg.Engine.known(Hi.run(h, n))), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), start.funs(h, n, ds, e)) : Wk.Rel(Prog.engine(Hi.Seed.runtime(n), _, Hi.run(h, n)), Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), Wk.Fresh.book(Hi.Seed.fuel(n), ds)), n, Wk.Fresh.book(Hi.Seed.fuel(n), ds), Bo.book(h))
  prog.rel(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), h, n, ds, e)

# Plain code
# ----------

def module.at(hs: List<&2, Nt.Home>, -l: Lk.Linker, -a: Bd.Book, -c: Bd.Book) -> {Bd.Walk.module(~Bd.Book, Bd.Walk{hs, l, a}) == Bd.Walk.module(~Bd.Book, Bd.Walk{hs, l, c}) : Maybe<&2, List<&2, Word(8n)>>}:
  match hs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def module.two(+w: Bd.Walk<Bd.Book>, +v: Bd.Walk<Bd.Book>, +a: Bd.Book, +c: Bd.Book, r: Wk.Two(w, v, a, c)) -> {Bd.Walk.module(~Bd.Book, w) == Bd.Walk.module(~Bd.Book, v) : Maybe<&2, List<&2, Word(8n)>>}:
  (+hs, (+l, (+x, +y))) = r
  %Equal.sym(Bd.Walk<Bd.Book>, w, Bd.Walk{hs, l, a}, x) : {Bd.Walk.module(~Bd.Book, _) == Bd.Walk.module(~Bd.Book, v) : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{hs, l, c}, y) : {Bd.Walk.module(~Bd.Book, Bd.Walk{hs, l, a}) == Bd.Walk.module(~Bd.Book, _) : Maybe<&2, List<&2, Word(8n)>>}
  module.at(hs, l, a, c)

# the module of the plain code of the defs t, of which kn is known
def Plain(rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> List<&2, Word(8n)>:
  Maybe.default(&2, List<&2, Word(8n)>, Bd.Walk.module(~Bd.Book, Prog.book(rt, Bd.Start.funs(kn), Bd.Book{t, kn})), Nil{})

def plain.unfold(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> {Bd.Book.plain(rt, t, kn) == Plain(rt, t, Bd.Known.plain(kn)) : List<&2, Word(8n)>}:
  {==}

def plain.rel(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) -> {Plain(Eg.Engine.runtime(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n)), Fr.Held(0n, Hi.run(h, n))) == Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)) : List<&2, Word(8n)>}:
  %Equal.sym(Ob.Obj, Eg.Engine.runtime(Hi.run(h, n)), Hi.Seed.runtime(n), Fr.runtime.ok(h, n)) : {Plain(_, Eg.Engine.defs(Hi.run(h, n)), Fr.Held(0n, Hi.run(h, n))) == Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)) : List<&2, Word(8n)>}
  %Fr.start.same(0n, h, n, ds, e) :
    {Plain(Hi.Seed.runtime(n), Eg.Engine.defs(Hi.run(h, n)), Fr.Held(0n, Hi.run(h, n))) == Maybe.default(&2, List<&2, Word(8n)>, Bd.Walk.module(~Bd.Book, Prog.book(Hi.Seed.runtime(n), _, Wk.Fresh.book(0n, ds))), Nil{}) : List<&2, Word(8n)>}
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => Maybe.default(&2, List<&2, Word(8n)>, m, Nil{}), Bd.Walk.module(~Bd.Book, Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Held(0n, Hi.run(h, n))), Wk.Plain.book(Hi.run(h, n)))), Bd.Walk.module(~Bd.Book, Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Held(0n, Hi.run(h, n))), Wk.Fresh.book(0n, ds))),
    module.two(Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Held(0n, Hi.run(h, n))), Wk.Plain.book(Hi.run(h, n))), Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Held(0n, Hi.run(h, n))), Wk.Fresh.book(0n, ds)), Wk.Plain.book(Hi.run(h, n)), Wk.Fresh.book(0n, ds), prog.two(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Held(0n, Hi.run(h, n))), h, n, ds, e)))

# FACT: the plain code of a program is the one of a fresh compile
def plain.same(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) ->
  {Bd.Book.plain(Eg.Engine.runtime(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n)), Eg.Engine.known(Hi.run(h, n))) == Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)) : List<&2, Word(8n)>}:
  %Equal.sym(List<&2, Word(8n)>, Bd.Book.plain(Eg.Engine.runtime(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n)), Eg.Engine.known(Hi.run(h, n))), Plain(Eg.Engine.runtime(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n)), Bd.Known.plain(Eg.Engine.known(Hi.run(h, n)))),
    plain.unfold(Eg.Engine.runtime(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n)), Eg.Engine.known(Hi.run(h, n)))) : {_ == Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)) : List<&2, Word(8n)>}
  %Equal.sym(Bd.Known, Bd.Known.plain(Eg.Engine.known(Hi.run(h, n))), Fr.Held(0n, Hi.run(h, n)), Fr.plain.eta(Eg.Engine.known(Hi.run(h, n)))) : {Plain(Eg.Engine.runtime(Hi.run(h, n)), Eg.Engine.defs(Hi.run(h, n)), _) == Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)) : List<&2, Word(8n)>}
  plain.rel(h, n, ds, e)

# The end of a compile
# --------------------

# a compile ends with the module p and an engine of the book b
def Ends(c: Eg.Compiled, p: List<&2, Word(8n)>, +n: Hi.Seed, +b: List<&2, Bk.Def>) -> Data:
  +c0 = c
  +p0 = p
  Sigma<&2, &2, List<&2, Hi.Op>, g => K.P2({c0 == Eg.Compiled{p0, Hi.run(g, n)} : Eg.Compiled}, {Bo.book(g) == b : List<&2, Bk.Def>})>

def end.ok(m: Maybe<&2, List<&2, Word(8n)>>, +g: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, g)) -> Ends(Eg.Compiled.end(m, Hi.run(g, n)), Bd.Module.first(m, u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds))), n, Bo.book(g)):
  match m:
    case Some{p}:
      Tuple{Con{Hi.Op.linked{False{}}, g}, Tuple{{==}, {==}}}
    case None{}:
      Tuple{Con{Hi.Op.linked{True{}}, g}, Tuple{Equal.cong(List<&2, Word(8n)>, Eg.Compiled, x => Eg.Compiled{x, Hi.run(Con{Hi.Op.linked{True{}}, g}, n)}, Bd.Book.plain(Eg.Engine.runtime(Hi.run(g, n)), Eg.Engine.defs(Hi.run(g, n)), Eg.Engine.known(Hi.run(g, n))), Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)), plain.same(g, n, ds, e)), {==}}}

def walk.end(hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, g)) ->
  Ends(Eg.Compiled.of(Bd.Walk{hs, l, Hi.run(g, n)}), Bd.Module.first(Bd.Walk.module(~Bd.Book, Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)}), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds))), n, Bo.book(g)):
  match hs:
    case Nil{}:
      end.ok(Lk.Linker.module(l), g, n, ds, e)
    case Con{_, _}:
      end.ok(None{}, g, n, ds, e)

def walks.end(+w: Bd.Walk<Eg.Engine>, +v: Bd.Walk<Bd.Book>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +b: List<&2, Bk.Def>, +e: Sp.Books.same(ds, b), r: Wk.Rel(w, v, n, Wk.Fresh.book(Hi.Seed.fuel(n), ds), b)) -> Ends(Eg.Compiled.of(w), Bd.Module.first(Bd.Walk.module(~Bd.Book, v), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds))), n, b):
  (+hs, (+l, (+g, +t))) = r
  +x = K.p2.fst({w == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v == Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}), t)
  +y = K.p2.fst({v == Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}, K.p2.snd({w == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v == Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}), t))
  +z = K.p2.snd({v == Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}, K.p2.snd({w == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v == Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}), t))
  %Equal.sym(Bd.Walk<Eg.Engine>, w, Bd.Walk{hs, l, Hi.run(g, n)}, x) : Ends(Eg.Compiled.of(_), Bd.Module.first(Bd.Walk.module(~Bd.Book, v), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds))), n, b)
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)}, y) : Ends(Eg.Compiled.of(Bd.Walk{hs, l, Hi.run(g, n)}), Bd.Module.first(Bd.Walk.module(~Bd.Book, _), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds))), n, b)
  %z : Ends(Eg.Compiled.of(Bd.Walk{hs, l, Hi.run(g, n)}), Bd.Module.first(Bd.Walk.module(~Bd.Book, Bd.Walk{hs, l, Wk.Fresh.book(Hi.Seed.fuel(n), ds)}), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds))), n, _)
  walk.end(hs, l, g, n, ds, Wk.same.book(ds, g, b, z, e))

# the module of a fresh compile
def Whole(+n: Hi.Seed, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  Bd.Module.first(Bd.Walk.module(~Bd.Book, Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), Wk.Fresh.book(Hi.Seed.fuel(n), ds))), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(0n, ds)))

def of.unfold(+rt: Ob.Obj, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known) -> {Bd.Book.build.of(rt, t, kn) == Bd.Module.first(Bd.Walk.module(~Bd.Book, Prog.book(rt, Bd.Start.funs(kn), Bd.Book{t, kn})), u => Plain(rt, t, Bd.Known.plain(kn))) : List<&2, Word(8n)>}:
  {==}

def build.unfold(+rt: Ob.Obj, +f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Book.build(rt, f, ds) == Bd.Book.build.of(rt, Bd.Defs.of(ds), Fr.Fresh(f, ds)) : List<&2, Word(8n)>}:
  {==}

def plain.fresh(+f: Nat, +ds: List<&2, Bk.Def>) -> {Bd.Known.plain(Fr.Fresh(f, ds)) == Fr.Fresh(0n, ds) : Bd.Known}:
  {==}

def whole.ok(+n: Hi.Seed, +ds: List<&2, Bk.Def>) -> {Bd.Book.build.of(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(Hi.Seed.fuel(n), ds)) == Whole(n, ds) : List<&2, Word(8n)>}:
  %plain.fresh(Hi.Seed.fuel(n), ds) : {Bd.Book.build.of(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(Hi.Seed.fuel(n), ds)) == Bd.Module.first(Bd.Walk.module(~Bd.Book, Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), Wk.Fresh.book(Hi.Seed.fuel(n), ds))), u => Plain(Hi.Seed.runtime(n), Bd.Defs.of(ds), _)) : List<&2, Word(8n)>}
  of.unfold(Hi.Seed.runtime(n), Bd.Defs.of(ds), Fr.Fresh(Hi.Seed.fuel(n), ds))

def compile.unfold(+st: Eg.Engine) -> {Eg.Engine.compile(st) == Eg.Compiled.of(Prog.engine(Eg.Engine.runtime(st), Bd.Start.funs(Eg.Engine.known(st)), st)) : Eg.Compiled}:
  {==}

# FACT: a compile of an engine gives the module of a fresh compile of its book, and
# an engine of the same book
def compile.ok(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h)) -> Ends(Eg.Engine.compile(Hi.run(h, n)), Whole(n, ds), n, Bo.book(h)):
  %Equal.sym(Eg.Compiled, Eg.Engine.compile(Hi.run(h, n)), Eg.Compiled.of(Prog.engine(Eg.Engine.runtime(Hi.run(h, n)), Bd.Start.funs(Eg.Engine.known(Hi.run(h, n))), Hi.run(h, n))), compile.unfold(Hi.run(h, n))) : Ends(_, Whole(n, ds), n, Bo.book(h))
  walks.end(Prog.engine(Eg.Engine.runtime(Hi.run(h, n)), Bd.Start.funs(Eg.Engine.known(Hi.run(h, n))), Hi.run(h, n)), Prog.book(Hi.Seed.runtime(n), Bd.Start.funs(Fr.Fresh(Hi.Seed.fuel(n), ds)), Wk.Fresh.book(Hi.Seed.fuel(n), ds)), n, ds, Bo.book(h), e, program.rel(h, n, ds, e))
