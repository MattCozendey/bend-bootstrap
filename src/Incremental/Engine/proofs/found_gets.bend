# The engine: what our solver says of a map of defs
# =================================================
#
# The walk of Facts reads the map by name only. So two maps that give the same def for each
# name have the same answer. Alike says this of the names that one of them has, which is Data.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./tables.bend as Tb

def Defs() -> Data:
  Nm.Trie<Bk.Def>

# the names of both maps
def Names(t: Defs(), u: Defs()) -> List<&2, List<&2, Word(8n)>>:
  Eg.Trie.names(Bk.Def, t, Eg.Trie.names(Bk.Def, u, Nil{}))

def Alike(+t: Defs(), +u: Defs()) -> Data:
  K.Same(Bk.Def, Names(t, u), t, u)

def same.con(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Defs(), +u: Defs(), +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool},
  x: {Nm.Trie.get(Bk.Def, j, t) == Nm.Trie.get(Bk.Def, j, u) : Maybe<&2, Bk.Def>}, next: St.In(rest, k) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}) ->
  {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(Bk.Def, _, t) == Nm.Trie.get(Bk.Def, _, u) : Maybe<&2, Bk.Def>}
      x
    case False{}:
      next(i)

def same.in(ks: List<&2, List<&2, Word(8n)>>, +t: Defs(), +u: Defs(), +k: List<&2, Word(8n)>, i: St.In(ks, k), a: K.Same(Bk.Def, ks, t, u)) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}:
  match ks:
    case Nil{}:
      K.ff({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, i)
    case Con{+j, +rest}:
      (x, y) = a
      same.con(Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, x, h => same.in(rest, t, u, k, h, y))

def alike.if(b: Bool, +t: Defs(), +u: Defs(), +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Names(t, u), k) == b : Bool}, a: Alike(t, u)) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}:
  match b:
    case True{}:
      same.in(Names(t, u), t, u, k, e, a)
    case False{}:
      Equal.trans(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, t), None{}, Nm.Trie.get(Bk.Def, k, u), Tb.trie.none(Bk.Def, t, Eg.Trie.names(Bk.Def, u, Nil{}), k, e),
        Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, u), None{}, Tb.trie.none(Bk.Def, u, Nil{}, k, Tb.trie.after(Bk.Def, t, Eg.Trie.names(Bk.Def, u, Nil{}), k, e))))

# FACT: maps that are alike give the same def for each name
def alike.at(+t: Defs(), +u: Defs(), a: Alike(t, u), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}:
  alike.if(Eg.Names.has(Names(t, u), k), t, u, k, {==}, a)

# The walk
# --------

def look.if(b: Bool, +k: List<&2, Word(8n)>, +t: Defs(), +u: Defs(), a: Alike(t, u)) -> {Fx.Look.if(b, k, t) == Fx.Look.if(b, k, u) : Fx.Look}:
  match b:
    case True{}:
      {==}
    case False{}:
      %alike.at(t, u, a, k) : {Fx.Look.of(Nm.Trie.get(Bk.Def, k, t)) == Fx.Look.of(_) : Fx.Look}
      {==}

def go.same(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +t: Defs(), +u: Defs(), +w: Fx.Walk, +a: Alike(t, u)) -> {Fx.Walk.go(n, ks, t, w) == Fx.Walk.go(n, ks, u, w) : Fx.Walk}:
  match n ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Con{+k, +rest}:
      +l = Fx.Walk.look(w, k, t)
      +v = Fx.Walk.leave(l, Fx.Walk.go(p, Fx.Look.names(l), t, Fx.Walk.enter(l, k, w)))
      %look.if(Fx.Walk.seen(w, k), k, t, u, a) :
        {Fx.Walk.go(1n+p, rest, t, v) == Fx.Walk.go(1n+p, rest, u, Fx.Walk.leave(_, Fx.Walk.go(p, Fx.Look.names(_), u, Fx.Walk.enter(_, k, w)))) : Fx.Walk}
      %go.same(p, Fx.Look.names(l), t, u, Fx.Walk.enter(l, k, w), a) :
        {Fx.Walk.go(1n+p, rest, t, v) == Fx.Walk.go(1n+p, rest, u, Fx.Walk.leave(l, _)) : Fx.Walk}
      go.same(1n+p, rest, t, u, v, a)

def rounds.same(m: Nat, +n: Nat, +t: Defs(), +u: Defs(), w: Fx.Walk, +a: Alike(t, u)) -> {Fx.Walk.rounds(m, n, t, w) == Fx.Walk.rounds(m, n, u, w) : Fx.Walk}:
  match m w:
    case 0n Fx.Walk{_, _, Nil{}, _}:
      {==}
    case 1n+_ Fx.Walk{_, _, Nil{}, _}:
      {==}
    case 0n Fx.Walk{_, _, Con{_, _}, _}:
      {==}
    case 1n++l Fx.Walk{+seen, +out, Con{+k, +ks}, +ok}:
      %go.same(n, Con{k, ks}, t, u, Fx.Walk{seen, out, Nil{}, ok}, a) :
        {Fx.Walk.rounds(l, n, t, Fx.Walk.go(n, Con{k, ks}, t, Fx.Walk{seen, out, Nil{}, ok})) == Fx.Walk.rounds(l, n, u, _) : Fx.Walk}
      rounds.same(l, n, t, u, Fx.Walk.go(n, Con{k, ks}, t, Fx.Walk{seen, out, Nil{}, ok}), a)

# FACT: so the walk from main, and the book that the solver gets, are the same
def walk.same(+n: Nat, +t: Defs(), +u: Defs(), a: Alike(t, u)) -> {Fx.Used.walk(n, t) == Fx.Used.walk(n, u) : Fx.Walk}:
  rounds.same(n, n, t, u, Fx.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}}, a)

# The answer
# ----------

# for any room n, so that Bend does not count that of the compiler
def main.same(m: Maybe<&2, Bk.Def>, +k: U32, +n: Nat, +t: Defs(), +u: Defs(), a: Alike(t, u), +e: {Fx.Walk.room() == n : Nat}) -> {Fx.Main.is_found(k, m, t) == Fx.Main.is_found(k, m, u) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, +T, _, _}}:
      %Equal.sym(Nat, Fx.Walk.room(), n, e) : {Fx.Walk.is_found(k, T, Fx.Used.walk(_, t)) == Fx.Walk.is_found(k, T, Fx.Used.walk(_, u)) : Bool}
      %walk.same(n, t, u, a) : {Fx.Walk.is_found(k, T, Fx.Used.walk(n, t)) == Fx.Walk.is_found(k, T, _) : Bool}
      {==}

def trie.same(+k: Nat, +n: Nat, +t: Defs(), +u: Defs(), +a: Alike(t, u), e: {Fx.Walk.room() == n : Nat}) -> {Fx.Trie.is_found(k, t) == Fx.Trie.is_found(k, u) : Bool}:
  %alike.at(t, u, a, Pg.Program.name.main()) : {Fx.Trie.is_found(k, t) == Fx.Main.is_found(U32.from_nat(k), _, u) : Bool}
  main.same(Nm.Trie.get(Bk.Def, Pg.Program.name.main(), t), U32.from_nat(k), n, t, u, a, e)

def if.same(k: Nat, +t: Defs(), +u: Defs(), a: Alike(t, u)) -> {Fx.Found.if(k, x => t) == Fx.Found.if(k, x => u) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      trie.same(1n+p, Fx.Walk.room(), t, u, a, {==})

# FACT: our solver says the same of maps that are alike
def found.same(+t: Defs(), +u: Defs(), +a: Alike(t, u)) -> {Fx.Trie.found(t) == Fx.Trie.found(u) : Bool}:
  %alike.at(t, u, a, Fx.Name.steps()) : {Fx.Trie.found(t) == Fx.Found.if(Fx.Steps.of(_), x => u) : Bool}
  if.same(Fx.Trie.steps(t), t, u, a)
