# The engine: its walk is the one of a fresh compile
# ==================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../spec.bend as Sp
import ./again.bend as Ag
import ./history.bend as Hi
import ./objects.bend as Oj
import ./books.bend as Bo
import ./fresh.bend as Fr

# the state of a fresh compile of ds with the fuel f
def Fresh.book(f: Nat, +ds: List<&2, Bk.Def>) -> Bd.Book:
  Bd.Book{Bd.Defs.of(ds), Fr.Fresh(f, ds)}

# the walk w of an engine and the walk v of a fresh compile are at the same place,
# with the state c of the fresh one, and an engine of the book b
def Rel(w: Bd.Walk<Eg.Engine>, v: Bd.Walk<Bd.Book>, +n: Hi.Seed, +c: Bd.Book, +b: List<&2, Bk.Def>) -> Data:
  +w0 = w
  +v0 = v
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Lk.Linker, l => Sigma<&2, &2, List<&2, Hi.Op>, g =>
    K.P2({w0 == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v0 == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}))>>>

def rel.at(+hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +c: Bd.Book) -> Rel(Bd.Walk{hs, l, Hi.run(g, n)}, Bd.Walk{hs, l, c}, n, c, Bo.book(g)):
  Tuple{hs, Tuple{l, Tuple{g, Tuple{{==}, Tuple{{==}, {==}}}}}}

# One object
# ----------

def make.got(y: Maybe<&2, Bd.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine) -> {Eg.Engine.make(y, s, k, st) == Bd.Got{y, Hi.Got.state(Eg.Engine.make(y, s, k, st))} : Bd.Got<Eg.Engine>}:
  match y:
    case Some{_}:
      {==}
    case None{}:
      {==}

def look.got(x: Maybe<&2, Bd.Out>, +s: Nt.Side, +k: List<&2, Word(8n)>, +st: Eg.Engine, -ks: List<&2, List<&2, Word(8n)>>, r: Oj.Right(x, Hi.Made(st, s, k), ks)) ->
  {Eg.Engine.look(x, s, k, st) == Bd.Got{Hi.Made(st, s, k), Hi.Got.state(Eg.Engine.look(x, s, k, st))} : Bd.Got<Eg.Engine>}:
  match x:
    case Some{+o}:
      (e, _) = r
      Equal.cong(Maybe<&2, Bd.Out>, Bd.Got<Eg.Engine>, m => Bd.Got{m, st}, Some{o}, Hi.Made(st, s, k), e)
    case None{}:
      make.got(Hi.Made(st, s, k), s, k, st)

# FACT: the engine gives the object of a fresh compile of its book
def got.engine(+h: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, h), +s: Nt.Side, +k: List<&2, Word(8n)>) ->
  {Eg.Engine.made(Hi.run(h, n), s, k) == Bd.Got{Bd.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Fr.Fresh(Hi.Seed.fuel(n), ds), s), Hi.run(Con{Hi.Op.made{s, k}, h}, n)} : Bd.Got<Eg.Engine>}:
  %Fr.made.same(Hi.Seed.fuel(n), s, k, h, n, ds, e) : {Eg.Engine.made(Hi.run(h, n), s, k) == Bd.Got{_, Hi.run(Con{Hi.Op.made{s, k}, h}, n)} : Bd.Got<Eg.Engine>}
  %Fr.held.ok(h, n) : {Eg.Engine.made(Hi.run(h, n), s, k) == Bd.Got{Bd.Known.made(Ag.Def.at(Hi.run(h, n), k), _, s), Hi.run(Con{Hi.Op.made{s, k}, h}, n)} : Bd.Got<Eg.Engine>}
  look.got(Eg.Entry.out(Ag.Entry.at(Hi.run(h, n), k), s), s, k, Hi.run(h, n), Eg.Entry.names(Ag.Entry.at(Hi.run(h, n), k)), Oj.objects.ok(h, n, k, s))

# A step
# ------

def got.rel(o: Maybe<&2, Bd.Out>, +x: Nt.Home, +hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +c: Bd.Book) -> Rel(Bd.Walk.got(~Eg.Engine, Bd.Got{o, Hi.run(g, n)}, x, hs, l), Bd.Walk.got(~Bd.Book, Bd.Got{o, c}, x, hs, l), n, c, Bo.book(g)):
  match o:
    case Some{Bd.Out{+ob, _, _}}:
      rel.at(Ob.Obj.homes(ob, hs), Lk.Linker.add(l, x, ob), g, n, c)
    case None{}:
      rel.at(hs, l, g, n, c)

def if.rel(b: Bool, x: Nt.Home, +hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, g)) ->
  Rel(Bd.Walk.if(~Eg.Engine, ~Eg.Engine.get, b, x, hs, l, Hi.run(g, n)), Bd.Walk.if(~Bd.Book, ~Bd.Book.get, b, x, hs, l, Fresh.book(Hi.Seed.fuel(n), ds)), n, Fresh.book(Hi.Seed.fuel(n), ds), Bo.book(g)):
  match b x:
    case True{} _:
      rel.at(hs, l, g, n, Fresh.book(Hi.Seed.fuel(n), ds))
    case False{} Nt.Home.rt{}:
      rel.at(hs, l, g, n, Fresh.book(Hi.Seed.fuel(n), ds))
    case False{} Nt.Home.def{+s, +k}:
      %Equal.sym(Bd.Got<Eg.Engine>, Eg.Engine.made(Hi.run(g, n), s, k), Bd.Got{Bd.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Fr.Fresh(Hi.Seed.fuel(n), ds), s), Hi.run(Con{Hi.Op.made{s, k}, g}, n)}, got.engine(g, n, ds, e, s, k)) :
        Rel(Bd.Walk.got(~Eg.Engine, _, Nt.Home.def{s, k}, hs, l), Bd.Walk.got(~Bd.Book, Bd.Book.get(Fresh.book(Hi.Seed.fuel(n), ds), Nt.Home.def{s, k}), Nt.Home.def{s, k}, hs, l), n, Fresh.book(Hi.Seed.fuel(n), ds), Bo.book(g))
      got.rel(Bd.Known.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Fr.Fresh(Hi.Seed.fuel(n), ds), s), Nt.Home.def{s, k}, hs, l, Con{Hi.Op.made{s, k}, g}, n, Fresh.book(Hi.Seed.fuel(n), ds))

# All steps
# ---------

def same.book(+ds: List<&2, Bk.Def>, +g: List<&2, Hi.Op>, +b: List<&2, Bk.Def>, u: {Bo.book(g) == b : List<&2, Bk.Def>}, e: Sp.Books.same(ds, b)) -> Fr.Same(ds, g):
  %Equal.sym(List<&2, Bk.Def>, Bo.book(g), b, u) : Sp.Books.same(ds, _)
  e

# two walks at the same place, and what follows
def next.rel(+q: Nat, +w: Bd.Walk<Eg.Engine>, +v: Bd.Walk<Bd.Book>, +n: Hi.Seed, +c: Bd.Book, +b: List<&2, Bk.Def>, r: Rel(w, v, n, c, b),
  ih: @+hs: List<&2, Nt.Home> -> @+l: Lk.Linker -> @+g: List<&2, Hi.Op> -> @+u: {Bo.book(g) == b : List<&2, Bk.Def>} -> Rel(Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, q, Bd.Walk{hs, l, Hi.run(g, n)}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{hs, l, c}), n, c, b)) ->
  Rel(Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, q, w), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, v), n, c, b):
  (+hs, (+l, (+g, +t))) = r
  +x = K.p2.fst({w == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}), t)
  +y = K.p2.fst({v == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}, K.p2.snd({w == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}), t))
  +z = K.p2.snd({v == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}, K.p2.snd({w == Bd.Walk{hs, l, Hi.run(g, n)} : Bd.Walk<Eg.Engine>}, K.P2({v == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>}, {Bo.book(g) == b : List<&2, Bk.Def>}), t))
  %Equal.sym(Bd.Walk<Eg.Engine>, w, Bd.Walk{hs, l, Hi.run(g, n)}, x) : Rel(Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, q, _), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, v), n, c, b)
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{hs, l, c}, y) : Rel(Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, q, Bd.Walk{hs, l, Hi.run(g, n)}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, _), n, c, b)
  ih(hs, l, g, z)

# FACT: an engine of the book ds collects what a fresh compile of ds does, and stays
# an engine of this book
def go.rel(p: Nat, hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +b: List<&2, Bk.Def>, +e: Sp.Books.same(ds, b), +u: {Bo.book(g) == b : List<&2, Bk.Def>}) ->
  Rel(Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, p, Bd.Walk{hs, l, Hi.run(g, n)}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, p, Bd.Walk{hs, l, Fresh.book(Hi.Seed.fuel(n), ds)}), n, Fresh.book(Hi.Seed.fuel(n), ds), b):
  match p hs:
    case 0n Nil{}:
      %u : Rel(Bd.Walk{Nil{}, l, Hi.run(g, n)}, Bd.Walk{Nil{}, l, Fresh.book(Hi.Seed.fuel(n), ds)}, n, Fresh.book(Hi.Seed.fuel(n), ds), _)
      rel.at(Nil{}, l, g, n, Fresh.book(Hi.Seed.fuel(n), ds))
    case 0n Con{+x, +rest}:
      %u : Rel(Bd.Walk.if(~Eg.Engine, ~Eg.Engine.get, Lk.Linker.has(l, x), x, rest, l, Hi.run(g, n)), Bd.Walk.if(~Bd.Book, ~Bd.Book.get, Lk.Linker.has(l, x), x, rest, l, Fresh.book(Hi.Seed.fuel(n), ds)), n, Fresh.book(Hi.Seed.fuel(n), ds), _)
      if.rel(Lk.Linker.has(l, x), x, rest, l, g, n, ds, same.book(ds, g, b, u, e))
    case 1n+q Nil{}:
      %u : Rel(Bd.Walk{Nil{}, l, Hi.run(g, n)}, Bd.Walk{Nil{}, l, Fresh.book(Hi.Seed.fuel(n), ds)}, n, Fresh.book(Hi.Seed.fuel(n), ds), _)
      rel.at(Nil{}, l, g, n, Fresh.book(Hi.Seed.fuel(n), ds))
    case 1n++q Con{+x, +rest}:
      next.rel(q, Bd.Walk.go(~Eg.Engine, ~Eg.Engine.get, q, Bd.Walk{Con{x, rest}, l, Hi.run(g, n)}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{Con{x, rest}, l, Fresh.book(Hi.Seed.fuel(n), ds)}), n, Fresh.book(Hi.Seed.fuel(n), ds), b, go.rel(q, Con{x, rest}, l, g, n, ds, b, e, u),
        +hs1 => +l1 => +g1 => +u1 => go.rel(q, hs1, l1, g1, n, ds, b, e, u1))

# Plain code
# ----------
#
# A program that is too large is compiled again without fuel, and without the
# objects of the engine.

# the state of such a compile from the engine st
def Plain.book(+st: Eg.Engine) -> Bd.Book:
  Bd.Book{Eg.Engine.defs(st), Fr.Held(0n, st)}

# the walks w and v are at the same place, with the states a and c
def Two(w: Bd.Walk<Bd.Book>, v: Bd.Walk<Bd.Book>, +a: Bd.Book, +c: Bd.Book) -> Data:
  +w0 = w
  +v0 = v
  Sigma<&2, &2, List<&2, Nt.Home>, hs => Sigma<&2, &2, Lk.Linker, l => K.P2({w0 == Bd.Walk{hs, l, a} : Bd.Walk<Bd.Book>}, {v0 == Bd.Walk{hs, l, c} : Bd.Walk<Bd.Book>})>>

def two.at(+hs: List<&2, Nt.Home>, +l: Lk.Linker, +a: Bd.Book, +c: Bd.Book) -> Two(Bd.Walk{hs, l, a}, Bd.Walk{hs, l, c}, a, c):
  Tuple{hs, Tuple{l, Tuple{{==}, {==}}}}

def two.got(o: Maybe<&2, Bd.Out>, +x: Nt.Home, +hs: List<&2, Nt.Home>, +l: Lk.Linker, +a: Bd.Book, +c: Bd.Book) -> Two(Bd.Walk.got(~Bd.Book, Bd.Got{o, a}, x, hs, l), Bd.Walk.got(~Bd.Book, Bd.Got{o, c}, x, hs, l), a, c):
  match o:
    case Some{Bd.Out{+ob, _, _}}:
      two.at(Ob.Obj.homes(ob, hs), Lk.Linker.add(l, x, ob), a, c)
    case None{}:
      two.at(hs, l, a, c)

def two.if(b: Bool, x: Nt.Home, +hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, g)) ->
  Two(Bd.Walk.if(~Bd.Book, ~Bd.Book.get, b, x, hs, l, Plain.book(Hi.run(g, n))), Bd.Walk.if(~Bd.Book, ~Bd.Book.get, b, x, hs, l, Fresh.book(0n, ds)), Plain.book(Hi.run(g, n)), Fresh.book(0n, ds)):
  match b x:
    case True{} _:
      two.at(hs, l, Plain.book(Hi.run(g, n)), Fresh.book(0n, ds))
    case False{} Nt.Home.rt{}:
      two.at(hs, l, Plain.book(Hi.run(g, n)), Fresh.book(0n, ds))
    case False{} Nt.Home.def{+s, +k}:
      %Fr.made.same(0n, s, k, g, n, ds, e) :
        Two(Bd.Walk.got(~Bd.Book, Bd.Got{Bd.Known.made(Ag.Def.at(Hi.run(g, n), k), Fr.Held(0n, Hi.run(g, n)), s), Plain.book(Hi.run(g, n))}, Nt.Home.def{s, k}, hs, l), Bd.Walk.got(~Bd.Book, Bd.Got{_, Fresh.book(0n, ds)}, Nt.Home.def{s, k}, hs, l), Plain.book(Hi.run(g, n)), Fresh.book(0n, ds))
      two.got(Bd.Known.made(Ag.Def.at(Hi.run(g, n), k), Fr.Held(0n, Hi.run(g, n)), s), Nt.Home.def{s, k}, hs, l, Plain.book(Hi.run(g, n)), Fresh.book(0n, ds))

def two.next(+q: Nat, +w: Bd.Walk<Bd.Book>, +v: Bd.Walk<Bd.Book>, +a: Bd.Book, +c: Bd.Book, r: Two(w, v, a, c), ih: @+hs: List<&2, Nt.Home> -> @+l: Lk.Linker -> Two(Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{hs, l, a}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{hs, l, c}), a, c)) ->
  Two(Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, w), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, v), a, c):
  (+hs, (+l, (+x, +y))) = r
  %Equal.sym(Bd.Walk<Bd.Book>, w, Bd.Walk{hs, l, a}, x) : Two(Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, _), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, v), a, c)
  %Equal.sym(Bd.Walk<Bd.Book>, v, Bd.Walk{hs, l, c}, y) : Two(Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{hs, l, a}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, _), a, c)
  ih(hs, l)

# FACT: the plain code of the engine's defs is that of the book ds
def two.go(p: Nat, hs: List<&2, Nt.Home>, +l: Lk.Linker, +g: List<&2, Hi.Op>, +n: Hi.Seed, +ds: List<&2, Bk.Def>, +e: Fr.Same(ds, g)) ->
  Two(Bd.Walk.go(~Bd.Book, ~Bd.Book.get, p, Bd.Walk{hs, l, Plain.book(Hi.run(g, n))}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, p, Bd.Walk{hs, l, Fresh.book(0n, ds)}), Plain.book(Hi.run(g, n)), Fresh.book(0n, ds)):
  match p hs:
    case 0n Nil{}:
      two.at(Nil{}, l, Plain.book(Hi.run(g, n)), Fresh.book(0n, ds))
    case 0n Con{+x, +rest}:
      two.if(Lk.Linker.has(l, x), x, rest, l, g, n, ds, e)
    case 1n+q Nil{}:
      two.at(Nil{}, l, Plain.book(Hi.run(g, n)), Fresh.book(0n, ds))
    case 1n++q Con{+x, +rest}:
      two.next(q, Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{Con{x, rest}, l, Plain.book(Hi.run(g, n))}), Bd.Walk.go(~Bd.Book, ~Bd.Book.get, q, Bd.Walk{Con{x, rest}, l, Fresh.book(0n, ds)}), Plain.book(Hi.run(g, n)), Fresh.book(0n, ds), two.go(q, Con{x, rest}, l, g, n, ds, e),
        +hs1 => +l1 => two.go(q, hs1, l1, g, n, ds, e))
