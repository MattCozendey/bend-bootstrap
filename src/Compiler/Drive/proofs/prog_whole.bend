# Programs: the whole program is well formed
# ==========================================
#
# A program has a part for each of its homes that has a def in the book. It is closed: so
# each jump finds its block, which is in the same object or in the one for the calls or the
# code of another def.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./name_eq.bend as E
import ./code_kit.bend as Ki
import ./call_defs.bend as Cf
import ./prog_homes.bend as H
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_land.bend as A
import ./prog_opt.bend as O
import ./prog_part.bend as T

# Sizes
# -----

def lt.of(a: Nat, b: Nat, m: Nat, h: Ki.Le(a, b), g: {Nat.is_lt(b, m) == True{} : Bool}) -> {Nat.is_lt(a, m) == True{} : Bool}:
  match a b m:
    case 0n 0n 0n:
      g
    case 0n 1n+_ 0n:
      g
    case 0n 0n 1n+_:
      {==}
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+(+p) 0n _:
      K.ff({Nat.is_lt(1n+p, m) == True{} : Bool}, h)
    case 1n+_ 1n+_ 0n:
      g
    case 1n+p 1n+q 1n+r:
      lt.of(p, q, r, h, g)

def le.before(a: Nat, m: Nat) -> Ki.Le(a, Nat.add(a, m)):
  match a m:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p m0:
      le.before(p, m0)

def term.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      d

def is_term(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def none.term(-G: Type, -v: Bk.Term, e: {None{} == Some{v} : Maybe<Bk.Term>}) -> G:
  K.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => is_term(m), None{}, Some{v}, e))

# a def of the book is not larger than the book
def units.if(hit: Bool, -n: List<&2, Word(8n)>, +S: Bk.Term, +w: Bk.Term, -o: Bool, -r: Maybe<Bk.Def>, +v: Bk.Term, +m: Nat, e: {Gh.bod(El.Book.get.if(hit, Bk.Def{n, S, w, o}, r)) == Some{v} : Maybe<Bk.Term>}, k: {Gh.bod(r) == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Term.units(v), m)) ->
  Ki.Le(Pl.Term.units(v), 1n+Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m)):
  match hit:
    case True{}:
      %Equal.cong(Maybe<Bk.Term>, Bk.Term, z => term.or(z, v), Some{w}, Some{v}, e) : Ki.Le(Pl.Term.units(_), 1n+Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m))
      Ki.le.up(Pl.Term.units(w), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m), Ki.le.trans(Pl.Term.units(w), Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m),
        Ki.le.after(Pl.Term.units(S), Pl.Term.units(w)), le.before(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m)))
    case False{}:
      Ki.le.up(Pl.Term.units(v), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m), Ki.le.trans(Pl.Term.units(v), m, Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m), k(e), Ki.le.after(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), m)))

def units.le(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Pl.Term.units(v), Bp.Book.nodes(ds)):
  match ds:
    case Nil{}:
      none.term(Ki.Le(Pl.Term.units(v), 0n), v, e)
    case Con{Bk.Def{+n, +S, +w, +o}, +rest}:
      units.if(Sd.Name.is_eq(n, k), n, S, w, o, El.Book.get(rest, k), v, Bp.Book.nodes(rest), e, z => units.le(rest, k, v, z))

# the premise that the plain blocks need. Its number stays as it is written (prog_part.bend)
def small.at(+ds: List<&2, Bk.Def>, small: Bp.Book.is_small(ds), +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> {Nat.is_lt(Pl.Term.units(Pl.Def.term(Cf.core(k, v))), U32.to_nat(33554432)) == True{} : Bool}:
  lt.of(Pl.Term.units(Pl.Def.term(Cf.core(k, v))), Bp.Book.nodes(ds), U32.to_nat(33554432), units.le(ds, k, v, e), (%small : {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == _ : Bool}; {==}))

# The object of a home
# --------------------

def Side.blocks(m: Maybe<&2, Bk.Def>, s: Nt.Side, +kn: Bd.Known) -> List<&2, Fl.Block>:
  match m:
    case Some{d}:
      Bp.Def.blocks(kn, s, d)
    case None{}:
      Nil{}

# the blocks that a program of the book ds has for the home h
def Home.blocks(h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  match h:
    case Nt.Home.def{s, k}:
      Side.blocks(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, Bd.Known.of(n, ds))
    case Nt.Home.rt{}:
      Nil{}

def home.of(m: Maybe<Bk.Term>, +s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, small: Bp.Book.is_small(ds), +k: List<&2, Word(8n)>, +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>}) ->
  O.Object.good(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, ds):
  match m:
    case Some{+v}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g) : O.Object.good(Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, ds)
      T.side.good(s, n, ds, k, v, e, g, small.at(ds, small, k, v, e))
    case None{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g) : O.Object.good(Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, ds)
      ({==}, ({==}, Unit{}))

# each object of a book is well formed
def home.good(h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>, small: Bp.Book.is_small(ds)) -> O.Object.good(Home.blocks(h, n, ds), h, ds):
  match h:
    case Nt.Home.def{+s, +k}:
      home.of(Gh.bod(El.Book.get(ds, k)), s, n, ds, small, k, {==}, Cf.get(ds, k))
    case Nt.Home.rt{}:
      ({==}, ({==}, Unit{}))

# Parts
# -----

# the parts of the homes hs in the program of ds
def Parts.of(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds))

# a home that is not in hs has no part
def part.none(m: Maybe<&2, Bk.Def>, +g: Nt.Home, -s: Nt.Side, -kn: Bd.Known, -ps: List<&2, Fs.Part>, +h: Nt.Home, a: {Nt.Home.is_eq(g, h) == False{} : Bool}, b: {Fs.Parts.has(ps, h) == False{} : Bool}) -> {Fs.Parts.has(Bp.Part.con(m, g, s, kn, ps), h) == False{} : Bool}:
  match m:
    case Some{_}:
      %Equal.sym(Bool, Nt.Home.is_eq(g, h), False{}, a) : {Bool.or(_, Fs.Parts.has(ps, h)) == False{} : Bool}
      b
    case None{}:
      b

def parts.none(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +e: {Bp.Homes.has(hs, h) == False{} : Bool}) -> {Fs.Parts.has(Parts.of(hs, n, ds), h) == False{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Ki.p2.use({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {Bp.Homes.has(rest, h) == False{} : Bool}, {Fs.Parts.has(Parts.of(Con{Nt.Home.def{s, k}, rest}, n, ds), h) == False{} : Bool}, P.or.false(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), e),
        a => b => part.none(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds), h, a, parts.none(rest, n, ds, h, b)))
    case Con{Nt.Home.rt{}, +rest}:
      parts.none(rest, n, ds, h, Ki.snd({Nt.Home.is_eq(Nt.Home.rt{}, h) == False{} : Bool}, {Bp.Homes.has(rest, h) == False{} : Bool}, P.or.false(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), e)))

def part.named(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +ps: List<&2, Fs.Part>, a: {Fs.Parts.has(ps, Nt.Home.def{s, k}) == False{} : Bool}, b: R.True(Fs.Blocks.are_of(Side.blocks(m, s, kn), Nt.Home.def{s, k}, 0n)), c: R.True(Fs.Parts.are_named(ps))) ->
  R.True(Fs.Parts.are_named(Bp.Part.con(m, Nt.Home.def{s, k}, s, kn, ps))):
  match m:
    case Some{+d}:
      %Equal.sym(Bool, Fs.Parts.has(ps, Nt.Home.def{s, k}), False{}, a) : R.True(Bool.and(Bool.and(Bool.not(_), Fs.Blocks.are_of(Bp.Def.blocks(kn, s, d), Nt.Home.def{s, k}, 0n)), Fs.Parts.are_named(ps)))
      K.and.i(Fs.Blocks.are_of(Bp.Def.blocks(kn, s, d), Nt.Home.def{s, k}, 0n), Fs.Parts.are_named(ps), b, c)
    case None{}:
      c

# the parts have the names of their homes
def parts.named(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: Bp.Book.is_small(ds), +once: R.True(Bp.Homes.are_once(hs))) -> R.True(Fs.Parts.are_named(Parts.of(hs, n, ds))):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.named(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, Bd.Known.of(n, ds), Parts.of(rest, n, ds), parts.none(rest, n, ds, Nt.Home.def{s, k}, P.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once))),
        Ki.fst(R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), R.P2(R.True(Pl.Blocks.fit(Home.blocks(Nt.Home.def{s, k}, n, ds), Fs.Room.most())), A.Blocks.land(Home.blocks(Nt.Home.def{s, k}, n, ds), Home.blocks(Nt.Home.def{s, k}, n, ds), ds)), home.good(Nt.Home.def{s, k}, n, ds, small)),
        parts.named(rest, n, ds, small, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once)))
    case Con{Nt.Home.rt{}, +rest}:
      parts.named(rest, n, ds, small, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), once))

# The blocks of a part
# --------------------

def Same(-cs: List<&2, Fl.Block>, -h: Nt.Home, -n: Nat, -ds: List<&2, Bk.Def>) -> Data:
  {cs == Home.blocks(h, n, ds) : List<&2, Fl.Block>}

def same.con(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, -ps: List<&2, Fs.Part>, -h: Nt.Home, -cs: List<&2, Fl.Block>, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>},
  g: P.Has(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), ps), h, cs), r: P.Has(ps, h, cs) -> Same(cs, h, n, ds)) -> Same(cs, h, n, ds):
  match m:
    case None{}:
      r(g)
    case Some{+d}:
      match g:
        case (True{}, (a, b)):
          %a : Same(cs, _, n, ds)
          %b : Same(_, Nt.Home.def{s, k}, n, ds)
          %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, e) : {Bp.Def.blocks(Bd.Known.of(n, ds), s, d) == Side.blocks(_, s, Bd.Known.of(n, ds)) : List<&2, Fl.Block>}
          {==}
        case (False{}, g2):
          r(g2)

# a part of the home h has the blocks of h
def has.same(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, -h: Nt.Home, -cs: List<&2, Fl.Block>, g: P.Has(Parts.of(hs, n, ds), h, cs)) -> Same(cs, h, n, ds):
  match hs:
    case Nil{}:
      Empty.absurd(Same(cs, h, n, ds), g)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      same.con(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, n, ds, Parts.of(rest, n, ds), h, cs, {==}, g, z => has.same(rest, n, ds, h, cs, z))
    case Con{Nt.Home.rt{}, +rest}:
      has.same(rest, n, ds, h, cs, g)

def at.home(+hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +u: Nat, a: P.At(Parts.of(hs, n, ds), h, u)) -> {Fl.Block.find(Fs.Parts.blocks(Parts.of(hs, n, ds)), Nt.Home.fn(h, u)) == Fl.Block.find(Home.blocks(h, n, ds), Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>}:
  match a:
    case (+cs, (g, e)):
      %has.same(hs, n, ds, h, cs, g) : {Fl.Block.find(Fs.Parts.blocks(Parts.of(hs, n, ds)), Nt.Home.fn(h, u)) == Fl.Block.find(_, Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>}
      e

# the parts have the blocks of each home that is there
def parts.find(+hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +u: Nat, has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), h)), named: R.True(Fs.Parts.are_named(Parts.of(hs, n, ds)))) ->
  {Fl.Block.find(Fs.Parts.blocks(Parts.of(hs, n, ds)), Nt.Home.fn(h, u)) == Fl.Block.find(Home.blocks(h, n, ds), Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>}:
  at.home(hs, n, ds, h, u, P.parts.find(Parts.of(hs, n, ds), h, u, has, named))

# The start and the runtime
# -------------------------

# all blocks of a program that starts with st
def All.blocks(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Fs.Prog{st, Parts.of(hs, n, ds)})

# a def has no block in the runtime and none in the start
def all.find(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, start: R.True(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})),
  named: R.True(Fs.Parts.are_named(Parts.of(hs, n, ds)))) -> {Fl.Block.find(All.blocks(st, hs, n, ds), Nt.Fn.def{s, k, u}) == Fl.Block.find(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}) : Maybe<&2, Fl.Block>}:
  +ps = Fs.Parts.blocks(Parts.of(hs, n, ds))
  +f = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +rest = List.append(&2, Fl.Block, st, ps)
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(All.blocks(st, hs, n, ds), f), Fl.Block.find(rest, f), Fl.Block.find(Home.blocks(Nt.Home.def{s, k}, n, ds), f),
    {==}, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Fl.Block.find(ps, f), Fl.Block.find(Home.blocks(Nt.Home.def{s, k}, n, ds), f), P.find.skip(st, ps, f, P.find.other(st, Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, start)), parts.find(hs, n, ds, Nt.Home.def{s, k}, u, has, named)))

# Jumps
# -----

# what the leaves need: the start has its names, the parts have theirs. st: the blocks that
# start the program
def Named(-st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>) -> Data:
  R.P2(R.True(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), R.True(Fs.Parts.are_named(Parts.of(hs, n, ds))))

# the program p takes a jump to f with n values
def All.takes(-st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, -f: Nt.Fn, -m: Nat) -> Data:
  O.Takes(All.blocks(st, hs, n, ds), f, m)

# the home of f has a def in the book, and the program is closed: so it has a part
def known.has(b: Bool, -c: Bool, e: {b == True{} : Bool}, h: R.True(Bool.or(Bool.not(b), c))) -> R.True(c):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(R.True(c), e)

def def.takes(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +m: Nat, g: Named(st, hs, n, ds), has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})),
  h: O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, m)) -> All.takes(st, hs, n, ds, Nt.Fn.def{s, k, u}, m):
  (a, b) = g
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(All.blocks(st, hs, n, ds), Nt.Fn.def{s, k, u}), Fl.Block.find(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}), all.find(st, hs, n, ds, s, k, u, a, has, b)) : R.True(Fs.Block.takes(_, m))
  h

def own.if(hit: Bool, +b: Fl.Block, -rest: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, -m: Nat, e: {Fl.Block.is_at(b, f) == hit : Bool}, a: R.True(Fl.Block.is_at(b, Nt.Home.fn(h, i))), t: R.True(Fs.Block.takes(Fl.Block.find.if(hit, b, z => Fl.Block.find(rest, f)), m)),
  k: O.Takes(rest, f, m) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>:
  match hit:
    case True{}:
      (i, L.same.name(b, Nt.Home.fn(h, i), f, a, e))
    case False{}:
      k(t)

# a block of the object cs has a name of its home
def own.name(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, -m: Nat, +a: R.True(Fs.Blocks.are_of(cs, h, i)), t: O.Takes(cs, f, m)) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>:
  match cs:
    case Nil{}:
      K.ff(Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>, t)
    case Con{+b, +rest}:
      own.if(Fl.Block.is_at(b, f), b, rest, h, i, f, m, {==}, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), a), t, z => own.name(rest, h, 1n+i, f, m, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), a), z))

# the calls of the def k
def call.jump(q: Maybe<Bk.Term>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), +e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, +b: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  c: A.Calls(ds, k, m), w: R.True(H.Fn.in(Nt.Fn.call(k), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, Nt.Fn.call(k), m):
  match q:
    case None{}:
      K.ff(All.takes(st, hs, n, ds, Nt.Fn.call(k), m), (%b : R.True(Pl.Info.takes(D.Info.made(_, ds), m)); c))
    case Some{+v}:
      def.takes(st, hs, n, ds, Nt.Side.call{}, k, 0n, m, g, known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{Nt.Side.call{}, k}), Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b), w),
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b) : O.Takes(Side.blocks(_, Nt.Side.call{}, Bd.Known.of(n, ds)), Nt.Fn.call(k), m);
          (%Nu.eq.nat(List.length(&2, Bool, Pl.Def.args(Cf.core(k, v))), m, (%b : R.True(Pl.Info.takes(D.Info.made(_, ds), m)); c)) : O.Takes(Bp.Def.blocks(Bd.Known.of(n, ds), Nt.Side.call{}, Cf.core(k, v)), Nt.Fn.call(k), _); T.call.takes(n, ds, k, v, b))))

# the code of the function k
def tree.jump(q: Maybe<Bk.Term>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), +e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, +b: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  o: R.True(Nat.is_eq(m, 1n)), c: A.Is_fun(ds, k), w: R.True(H.Fn.in(Nt.Fn.tree(k), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, Nt.Fn.tree(k), m):
  match q:
    case None{}:
      K.ff(All.takes(st, hs, n, ds, Nt.Fn.tree(k), m), (%Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), None{}, Sg.sig.get(ds, k), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, z => Sg.sgm(z), Gh.bod(El.Book.get(ds, k)), None{}, e)) :
        R.True(Pl.Sig.is_fun(_)); c))
    case Some{+v}:
      def.takes(st, hs, n, ds, Nt.Side.tree{}, k, 0n, m, g, known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{Nt.Side.tree{}, k}), Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b), w),
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b) : O.Takes(Side.blocks(_, Nt.Side.tree{}, Bd.Known.of(n, ds)), Nt.Fn.tree(k), m);
          (%Equal.sym(Nat, m, 1n, Nu.eq.nat(m, 1n, o)) : O.Takes(Bp.Def.blocks(Bd.Known.of(n, ds), Nt.Side.tree{}, Cf.core(k, v)), Nt.Fn.tree(k), _); T.tree.takes(n, ds, k, v, e, c))))

# the block that joins two lists
def join.jump(-st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, +m: Nat, o: R.True(Nat.is_eq(m, 3n))) -> All.takes(st, hs, n, ds, Nt.Fn.rt{67n}, m):
  %Equal.sym(Nat, m, 3n, Nu.eq.nat(m, 3n, o)) : All.takes(st, hs, n, ds, Nt.Fn.rt{67n}, _)
  {==}

# Codes
# -----

# a jump of the object for the side s of the def k
def own.jump(-f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), u: Sigma<&2, &2, Nat, u => {Nt.Home.fn(Nt.Home.def{s, k}, u) == f : Nt.Fn}>, t: O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), f, m)) -> All.takes(st, hs, n, ds, f, m):
  (+i, +e) = u
  %e : All.takes(st, hs, n, ds, _, m)
  def.takes(st, hs, n, ds, s, k, i, m, g, has, (%Equal.sym(Nt.Fn, Nt.Home.fn(Nt.Home.def{s, k}, i), f, e) : O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), _, m); t))

def join.both(+f: Nt.Fn, -st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, +m: Nat, p: R.P2({f == Nt.Fn.rt{67n} : Nt.Fn}, R.True(Nat.is_eq(m, 3n)))) -> All.takes(st, hs, n, ds, f, m):
  (e, o) = p
  %Equal.sym(Nt.Fn, f, Nt.Fn.rt{67n}, e) : All.takes(st, hs, n, ds, _, m)
  join.jump(st, hs, n, ds, m, o)

def tree.both(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), p: R.P2(R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j)), w: R.True(H.Fn.in(Nt.Fn.tree(j), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  All.takes(st, hs, n, ds, Nt.Fn.tree(j), m):
  (o, c) = p
  tree.jump(Gh.bod(El.Book.get(ds, j)), st, hs, n, ds, j, m, g, {==}, Cf.get(ds, j), o, c, w)

def jump.ok(+f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Lands(f, m, Home.blocks(Nt.Home.def{s, k}, n, ds), ds), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, f, m):
  match h:
    case (True{}, +t):
      own.jump(f, m, st, hs, n, ds, s, k, g, has, names, own.name(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n, f, m, names, t), t)
    case (False{}, (True{}, (+j, (+e, c)))):
      %Equal.sym(Nt.Fn, f, Nt.Fn.call(j), e) : All.takes(st, hs, n, ds, _, m)
      call.jump(Gh.bod(El.Book.get(ds, j)), st, hs, n, ds, j, m, g, {==}, Cf.get(ds, j), c, (%e : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(hs, n, ds))); w))
    case (False{}, (False{}, (True{}, (+j, (+e, p))))):
      %Equal.sym(Nt.Fn, f, Nt.Fn.tree(j), e) : All.takes(st, hs, n, ds, _, m)
      tree.both(st, hs, n, ds, j, m, g, p, (%e : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(hs, n, ds))); w))
    case (False{}, (False{}, (False{}, p))):
      join.both(f, st, hs, n, ds, m, p)

def two.ok(+a: Bool, +b: Bool, +c: Bool, -d: Bool, +w: R.True(Bool.and(a, b)), f: R.True(a) -> R.True(c), g: R.True(b) -> R.True(d)) -> R.True(Bool.and(c, d)):
  K.and.i(c, d, f(K.and.l(a, b, w)), g(K.and.r(a, b, w)))

# Fs.Code.jumps takes the three parts from the left
def arm.ok(+a: Bool, +b: Bool, +c: Bool, +i: Bool, +j: Bool, -k: Bool, +w: R.True(Bool.and(a, Bool.and(b, c))), f: R.True(a) -> R.True(i), g: R.True(b) -> R.True(j), h: R.True(c) -> R.True(k)) -> R.True(Bool.and(Bool.and(i, j), k)):
  K.and.i(Bool.and(i, j), k, K.and.i(i, j, f(K.and.l(a, Bool.and(b, c), w)), g(K.and.l(b, c, K.and.r(a, Bool.and(b, c), w)))), h(K.and.r(b, c, K.and.r(a, Bool.and(b, c), w))))

# the jumps of a code find their blocks
def code.ok(c: Fl.Code, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Code.land(c, Home.blocks(Nt.Home.def{s, k}, n, ds), ds), +w: R.True(H.Code.in(c, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> R.True(Fs.Code.jumps(c, All.blocks(st, hs, n, ds))):
  match c:
    case Fl.Code.op{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Op.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.push{+f, +as, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), K.and.r(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds))), w)))
    case Fl.Code.open{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.split{_, +a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.unpair{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.pair{_, +a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.data{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.rfl{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.norm{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.mat{+a, _, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.more{+a, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.num{_, +a, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.test{_, +a, +b, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(b, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Atom.in(b, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)))), w)), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.arm{+a, _, _, +x, +l, +y}:
      (i, (o, j)) = h
      arm.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(l, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(l, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(l, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(l, st, hs, n, ds, s, k, g, has, names, o, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.jump{+f, +as}:
      jump.ok(f, List.length(&2, Fl.Atom, as), st, hs, n, ds, s, k, g, has, names, h, K.and.l(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}
