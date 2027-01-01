# Programs: the whole program is well formed
# ==========================================
#
# A program has a part for each of its homes that has a def in the book. It is closed: so
# each jump finds its block, which is in the same object or in the one for the calls or the
# code of another def.

import Base
import ../../shared.bend as Cfg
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
import ../../Native/proofs/same.bend as Same
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Runtime/impl.bend as Rt
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./code_kit.bend as Ki
import ./call_defs.bend as Cf
import ./prog_homes.bend as H
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_land.bend as A
import ./prog_opt.bend as O
import ./prog_part.bend as T
import ../../../Shared/proofs/nums.bend as Nms

# Sizes
# -----

def lt.of(a: Nat, b: Nat, m: Nat, h: Ki.Le(a, b), g: {Nat.is_lt(b, m) == True{} : Bool}) -> {Nat.is_lt(a, m) == True{} : Bool}:
  match a b m:
    case 0n 0n 0n: g
    case 0n 1n+_ 0n: g
    case 0n 0n 1n+_: {==}
    case 0n 1n+_ 1n+_: {==}
    case 1n+(+p) 0n _: K.ff({Nat.is_lt(1n+p, m) == True{} : Bool}, h)
    case 1n+_ 1n+_ 0n: g
    case 1n+p 1n+q 1n+r: lt.of(p, q, r, h, g)

def le.before(a: Nat, m: Nat) -> Ki.Le(a, Nat.add(a, m)):
  match a m:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+p m0: le.before(p, m0)

def term.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{t}: t
    case None{}: d

def is_term(m: Maybe<Bk.Term>) -> Bool:
  match m:
    case Some{_}: True{}
    case None{}: False{}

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
    case Nil{}: none.term(Ki.Le(Pl.Term.units(v), 0n), v, e)
    case Con{Bk.Def{+n, +S, +w, +o}, +rest}: units.if(Sd.Name.is_eq(n, k), n, S, w, o, El.Book.get(rest, k), v, Bp.Book.nodes(rest), e, z => units.le(rest, k, v, z))

# the premise that the plain blocks need. Its number stays as it is written (prog_part.bend)
def small.at(+ds: List<&2, Bk.Def>, small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> {Nat.is_lt(Pl.Term.units(Pl.Def.term(Cf.core(k, v))), U32.to_nat(33554432)) == True{} : Bool}:
  lt.of(Pl.Term.units(Pl.Def.term(Cf.core(k, v))), Bp.Book.nodes(ds), U32.to_nat(33554432), units.le(ds, k, v, e), (%small : {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == _ : Bool}; {==}))

# The object of a home
# --------------------

def Side.blocks(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, s: Nt.Side, +kn: Bd.Known) -> List<&2, Fl.Block>:
  match m:
    case Some{d}: Bp.Def.blocks(~limits, kn, s, d)
    case None{}: Nil{}

# the blocks that a program of the book ds has for the home h
def Home.blocks(~limits: Cfg.Limits, h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  match h:
    case Nt.Home.def{s, k}: Side.blocks(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, Bd.Known.of(~limits, n, ds))
    case Nt.Home.rt{}: Nil{}

def home.of(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>}) ->
  O.Object.good(~limits, Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, ds):
  match m:
    case Some{+v}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g) : O.Object.good(~limits, Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), Nt.Home.def{s, k}, ds)
      T.side.good(~limits, s, n, ds, k, v, e, g)
    case None{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g) : O.Object.good(~limits, Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), Nt.Home.def{s, k}, ds)
      ({==}, Unit{})

# each object of a book is good
def home.good(~limits: Cfg.Limits, h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> O.Object.good(~limits, Home.blocks(~limits, h, n, ds), h, ds):
  match h:
    case Nt.Home.def{+s, +k}: home.of(~limits, Gh.bod(El.Book.get(ds, k)), s, n, ds, k, {==}, Cf.get(ds, k))
    case Nt.Home.rt{}: ({==}, Unit{})

# its blocks have the names of their places
def home.named(~limits: Cfg.Limits, +h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> R.True(Fs.Blocks.are_of(Home.blocks(~limits, h, n, ds), h, 0n)):
  Ki.fst(R.True(Fs.Blocks.are_of(Home.blocks(~limits, h, n, ds), h, 0n)), A.Blocks.land(~limits, Home.blocks(~limits, h, n, ds), Home.blocks(~limits, h, n, ds), ds), home.good(~limits, h, n, ds))

def fit.of(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +s: Nt.Side, +n: Nat, +ds: List<&2, Bk.Def>, small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +k: List<&2, Word(8n)>, e: {Gh.bod(El.Book.get(ds, k)) == m : Maybe<Bk.Term>}, +g: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m, k) : Maybe<&2, Bk.Def>}) ->
  O.Object.fit(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds)):
  match m:
    case Some{+v}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g) : O.Object.fit(Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)))
      T.side.fit(~limits, s, n, ds, k, v, g, small.at(ds, small, k, v, e))
    case None{}:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g) : O.Object.fit(Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)))
      {==}

# and Select can write them when the book is small
def home.fit(~limits: Cfg.Limits, h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>, small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}) -> O.Object.fit(Home.blocks(~limits, h, n, ds)):
  match h:
    case Nt.Home.def{+s, +k}: fit.of(~limits, Gh.bod(El.Book.get(ds, k)), s, n, ds, small, k, {==}, Cf.get(ds, k))
    case Nt.Home.rt{}: {==}

# Parts
# -----

# the parts of the homes hs in the program of ds
def Parts.of(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  Bp.Homes.parts(~limits, hs, Bd.Defs.of(ds), Bd.Known.of(~limits, n, ds))

# a home that is not in hs has no part
def part.none(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +g: Nt.Home, -s: Nt.Side, -kn: Bd.Known, -ps: List<&2, Fs.Part>, +h: Nt.Home, a: {Nt.Home.is_eq(g, h) == False{} : Bool}, b: {Fs.Parts.has(ps, h) == False{} : Bool}) -> {Fs.Parts.has(Bp.Part.con(~limits, m, g, s, kn, ps), h) == False{} : Bool}:
  match m:
    case Some{_}:
      %Equal.sym(Bool, Nt.Home.is_eq(g, h), False{}, a) : {Bool.or(_, Fs.Parts.has(ps, h)) == False{} : Bool}
      b
    case None{}: b

def parts.none(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +e: {Bp.Homes.has(hs, h) == False{} : Bool}) -> {Fs.Parts.has(Parts.of(~limits, hs, n, ds), h) == False{} : Bool}:
  match hs:
    case Nil{}: {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Ki.p2.use({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {Bp.Homes.has(rest, h) == False{} : Bool}, {Fs.Parts.has(Parts.of(~limits, Con{Nt.Home.def{s, k}, rest}, n, ds), h) == False{} : Bool}, P.or.false(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), e),
        a => b => part.none(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), Parts.of(~limits, rest, n, ds), h, a, parts.none(~limits, rest, n, ds, h, b)))
    case Con{Nt.Home.rt{}, +rest}:
      parts.none(~limits, rest, n, ds, h, Ki.snd({Nt.Home.is_eq(Nt.Home.rt{}, h) == False{} : Bool}, {Bp.Homes.has(rest, h) == False{} : Bool}, P.or.false(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), e)))

def part.named(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +ps: List<&2, Fs.Part>, a: {Fs.Parts.has(ps, Nt.Home.def{s, k}) == False{} : Bool}, b: R.True(Fs.Blocks.are_of(Side.blocks(~limits, m, s, kn), Nt.Home.def{s, k}, 0n)), c: R.True(Fs.Parts.are_named(ps))) ->
  R.True(Fs.Parts.are_named(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, kn, ps))):
  match m:
    case Some{+d}:
      %Equal.sym(Bool, Fs.Parts.has(ps, Nt.Home.def{s, k}), False{}, a) : R.True(Bool.and(Bool.and(Bool.not(_), Fs.Blocks.are_of(Bp.Def.blocks(~limits, kn, s, d), Nt.Home.def{s, k}, 0n)), Fs.Parts.are_named(ps)))
      K.and.i(Fs.Blocks.are_of(Bp.Def.blocks(~limits, kn, s, d), Nt.Home.def{s, k}, 0n), Fs.Parts.are_named(ps), b, c)
    case None{}: c

# the parts have the names of their homes
def parts.named(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +once: R.True(Bp.Homes.are_once(hs))) -> R.True(Fs.Parts.are_named(Parts.of(~limits, hs, n, ds))):
  match hs:
    case Nil{}: {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.named(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, Bd.Known.of(~limits, n, ds), Parts.of(~limits, rest, n, ds), parts.none(~limits, rest, n, ds, Nt.Home.def{s, k}, P.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once))),
        home.named(~limits, Nt.Home.def{s, k}, n, ds),
        parts.named(~limits, rest, n, ds, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once)))
    case Con{Nt.Home.rt{}, +rest}:
      parts.named(~limits, rest, n, ds, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), once))

# The blocks of a part
# --------------------

def Same(~limits: Cfg.Limits, -cs: List<&2, Fl.Block>, -h: Nt.Home, -n: Nat, -ds: List<&2, Bk.Def>) -> Data:
  {cs == Home.blocks(~limits, h, n, ds) : List<&2, Fl.Block>}

def same.con(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, Bk.Def>, -ps: List<&2, Fs.Part>, -h: Nt.Home, -cs: List<&2, Fl.Block>, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>},
  g: P.Has(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), ps), h, cs), r: P.Has(ps, h, cs) -> Same(~limits, cs, h, n, ds)) -> Same(~limits, cs, h, n, ds):
  match m:
    case None{}: r(g)
    case Some{+d}:
      match g:
        case (True{}, (a, b)):
          %a : Same(~limits, cs, _, n, ds)
          %b : Same(~limits, _, Nt.Home.def{s, k}, n, ds)
          %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, e) : {Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d) == Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)) : List<&2, Fl.Block>}
          {==}
        case (False{}, g2): r(g2)

# a part of the home h has the blocks of h
def has.same(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, -h: Nt.Home, -cs: List<&2, Fl.Block>, g: P.Has(Parts.of(~limits, hs, n, ds), h, cs)) -> Same(~limits, cs, h, n, ds):
  match hs:
    case Nil{}: Empty.absurd(Same(~limits, cs, h, n, ds), g)
    case Con{Nt.Home.def{+s, +k}, +rest}: same.con(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, n, ds, Parts.of(~limits, rest, n, ds), h, cs, {==}, g, z => has.same(~limits, rest, n, ds, h, cs, z))
    case Con{Nt.Home.rt{}, +rest}: has.same(~limits, rest, n, ds, h, cs, g)

def at.home(~limits: Cfg.Limits, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +u: Nat, a: P.At(Parts.of(~limits, hs, n, ds), h, u)) -> {Fl.Block.find(Fs.Parts.blocks(Parts.of(~limits, hs, n, ds)), Nt.Home.fn(h, u)) == Fl.Block.find(Home.blocks(~limits, h, n, ds), Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>}:
  match a:
    case (+cs, (g, e)):
      %has.same(~limits, hs, n, ds, h, cs, g) : {Fl.Block.find(Fs.Parts.blocks(Parts.of(~limits, hs, n, ds)), Nt.Home.fn(h, u)) == Fl.Block.find(_, Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>}
      e

# the parts have the blocks of each home that is there
def parts.find(~limits: Cfg.Limits, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +u: Nat, has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), h)), named: R.True(Fs.Parts.are_named(Parts.of(~limits, hs, n, ds)))) ->
  {Fl.Block.find(Fs.Parts.blocks(Parts.of(~limits, hs, n, ds)), Nt.Home.fn(h, u)) == Fl.Block.find(Home.blocks(~limits, h, n, ds), Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>}:
  at.home(~limits, hs, n, ds, h, u, P.parts.find(Parts.of(~limits, hs, n, ds), h, u, has, named))

# The start and the runtime
# -------------------------

# all blocks of a program that starts with st
def All.blocks(~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Fs.Prog{st, Parts.of(~limits, hs, n, ds)})

# a def has no block in the runtime and none in the start
def all.find(~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, start: R.True(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})),
  named: R.True(Fs.Parts.are_named(Parts.of(~limits, hs, n, ds)))) -> {Fl.Block.find(All.blocks(~limits, st, hs, n, ds), Nt.Fn.def{s, k, u}) == Fl.Block.find(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}) : Maybe<&2, Fl.Block>}:
  +ps = Fs.Parts.blocks(Parts.of(~limits, hs, n, ds))
  +f = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +rest = List.append(&2, Fl.Block, st, ps)
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(All.blocks(~limits, st, hs, n, ds), f), Fl.Block.find(rest, f), Fl.Block.find(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), f),
    {==}, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Fl.Block.find(ps, f), Fl.Block.find(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), f), P.find.skip(st, ps, f, P.find.other(st, Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, start)), parts.find(~limits, hs, n, ds, Nt.Home.def{s, k}, u, has, named)))

# Jumps
# -----

# what the leaves need: the start has its names, the parts have theirs. st: the blocks that
# start the program
def Named(~limits: Cfg.Limits, -st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>) -> Data:
  R.P2(R.True(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())), R.True(Fs.Parts.are_named(Parts.of(~limits, hs, n, ds))))

# the program p takes a jump to f with n values
def All.takes(~limits: Cfg.Limits, -st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, -f: Nt.Fn, -m: Nat) -> Data:
  O.Takes(All.blocks(~limits, st, hs, n, ds), f, m)

# the home of f has a def in the book, and the program is closed: so it has a part
def known.has(b: Bool, -c: Bool, e: {b == True{} : Bool}, h: R.True(Bool.or(Bool.not(b), c))) -> R.True(c):
  match b:
    case True{}: h
    case False{}: K.ff(R.True(c), e)

def def.takes(~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +m: Nat, g: Named(~limits, st, hs, n, ds), has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})),
  h: O.Takes(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}, m)) -> All.takes(~limits, st, hs, n, ds, Nt.Fn.def{s, k, u}, m):
  (a, b) = g
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(All.blocks(~limits, st, hs, n, ds), Nt.Fn.def{s, k, u}), Fl.Block.find(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Fn.def{s, k, u}), all.find(~limits, st, hs, n, ds, s, k, u, a, has, b)) : R.True(Fs.Block.takes(_, m))
  h

def own.if(hit: Bool, +b: Fl.Block, -rest: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, -m: Nat, e: {Fl.Block.is_at(b, f) == hit : Bool}, a: R.True(Fl.Block.is_at(b, Nt.Home.fn(h, i))), t: R.True(Fs.Block.takes(Fl.Block.find.if(hit, b, z => Fl.Block.find(rest, f)), m)),
  k: O.Takes(rest, f, m) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>:
  match hit:
    case True{}: (i, L.same.name(b, Nt.Home.fn(h, i), f, a, e))
    case False{}: k(t)

# a block of the object cs has a name of its home
def own.name(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, -m: Nat, +a: R.True(Fs.Blocks.are_of(cs, h, i)), t: O.Takes(cs, f, m)) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>:
  match cs:
    case Nil{}: K.ff(Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>, t)
    case Con{+b, +rest}:
      own.if(Fl.Block.is_at(b, f), b, rest, h, i, f, m, {==}, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), a), t, z => own.name(rest, h, 1n+i, f, m, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), a), z))

# the calls of the def k
def call.jump(~limits: Cfg.Limits, q: Maybe<Bk.Term>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, g: Named(~limits, st, hs, n, ds), +e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, +b: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  c: A.Calls(~limits, ds, k, m), w: R.True(H.Fn.in(Nt.Fn.call(k), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> All.takes(~limits, st, hs, n, ds, Nt.Fn.call(k), m):
  match q:
    case None{}: K.ff(All.takes(~limits, st, hs, n, ds, Nt.Fn.call(k), m), (%b : R.True(Pl.Info.takes(D.Info.made(~limits, _, ds), m)); c))
    case Some{+v}:
      def.takes(~limits, st, hs, n, ds, Nt.Side.call{}, k, 0n, m, g, known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{Nt.Side.call{}, k}), Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b), w),
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b) : O.Takes(Side.blocks(~limits, _, Nt.Side.call{}, Bd.Known.of(~limits, n, ds)), Nt.Fn.call(k), m);
          (%Nu.eq.nat(List.length(&2, Bool, Pl.Def.args(Cf.core(k, v))), m, (%b : R.True(Pl.Info.takes(D.Info.made(~limits, _, ds), m)); c)) : O.Takes(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), Nt.Side.call{}, Cf.core(k, v)), Nt.Fn.call(k), _); T.call.takes(~limits, n, ds, k, v, b))))

# the code of the function k
def tree.jump(~limits: Cfg.Limits, q: Maybe<Bk.Term>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, g: Named(~limits, st, hs, n, ds), +e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, +b: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  o: R.True(Nat.is_eq(m, 1n)), c: A.Is_fun(ds, k), w: R.True(H.Fn.in(Nt.Fn.tree(k), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> All.takes(~limits, st, hs, n, ds, Nt.Fn.tree(k), m):
  match q:
    case None{}:
      K.ff(All.takes(~limits, st, hs, n, ds, Nt.Fn.tree(k), m), (%Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), None{}, Sg.sig.get(ds, k), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, z => Sg.sgm(z), Gh.bod(El.Book.get(ds, k)), None{}, e)) :
        R.True(Pl.Sig.is_fun(_)); c))
    case Some{+v}:
      def.takes(~limits, st, hs, n, ds, Nt.Side.tree{}, k, 0n, m, g, known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{Nt.Side.tree{}, k}), Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b), w),
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b) : O.Takes(Side.blocks(~limits, _, Nt.Side.tree{}, Bd.Known.of(~limits, n, ds)), Nt.Fn.tree(k), m);
          (%Equal.sym(Nat, m, 1n, Nu.eq.nat(m, 1n, o)) : O.Takes(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), Nt.Side.tree{}, Cf.core(k, v)), Nt.Fn.tree(k), _); T.tree.takes(~limits, n, ds, k, v, e, c))))

# the block that joins two lists
def join.jump(~limits: Cfg.Limits, -st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, +m: Nat, o: R.True(Nat.is_eq(m, 3n))) -> All.takes(~limits, st, hs, n, ds, Nt.Fn.rt{Nms.n67()}, m):
  %Equal.sym(Nat, m, 3n, Nu.eq.nat(m, 3n, o)) : All.takes(~limits, st, hs, n, ds, Nt.Fn.rt{Nms.n67()}, _)
  {==}

# Codes
# -----

# a jump of the object for the side s of the def k
def own.jump(~limits: Cfg.Limits, -f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(~limits, st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})), u: Sigma<&2, &2, Nat, u => {Nt.Home.fn(Nt.Home.def{s, k}, u) == f : Nt.Fn}>, t: O.Takes(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), f, m)) -> All.takes(~limits, st, hs, n, ds, f, m):
  (+i, +e) = u
  %e : All.takes(~limits, st, hs, n, ds, _, m)
  def.takes(~limits, st, hs, n, ds, s, k, i, m, g, has, (%Equal.sym(Nt.Fn, Nt.Home.fn(Nt.Home.def{s, k}, i), f, e) : O.Takes(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), _, m); t))

def own.both(~limits: Cfg.Limits, +f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(~limits, st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), +t: O.Takes(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), f, m)) -> All.takes(~limits, st, hs, n, ds, f, m):
  own.jump(~limits, f, m, st, hs, n, ds, s, k, g, has, own.name(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n, f, m, names, t), t)

def join.both(~limits: Cfg.Limits, +f: Nt.Fn, -st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, +m: Nat, p: R.P2({f == Nt.Fn.rt{Nms.n67()} : Nt.Fn}, R.True(Nat.is_eq(m, 3n)))) -> All.takes(~limits, st, hs, n, ds, f, m):
  (e, o) = p
  %Equal.sym(Nt.Fn, f, Nt.Fn.rt{Nms.n67()}, e) : All.takes(~limits, st, hs, n, ds, _, m)
  join.jump(~limits, st, hs, n, ds, m, o)

def call.at(~limits: Cfg.Limits, +f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +m: Nat, g: Named(~limits, st, hs, n, ds), +e: {f == Nt.Fn.call(j) : Nt.Fn}, c: A.Calls(~limits, ds, j, m), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) ->
  All.takes(~limits, st, hs, n, ds, f, m):
  %Equal.sym(Nt.Fn, f, Nt.Fn.call(j), e) : All.takes(~limits, st, hs, n, ds, _, m)
  call.jump(~limits, Gh.bod(El.Book.get(ds, j)), st, hs, n, ds, j, m, g, {==}, Cf.get(ds, j), c, (%e : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))); w))

def call.both(~limits: Cfg.Limits, +f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(~limits, st, hs, n, ds), p: Sigma<&2, &2, List<&2, Word(8n)>, j => R.P2({f == Nt.Fn.call(j) : Nt.Fn}, A.Calls(~limits, ds, j, m))>, w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) ->
  All.takes(~limits, st, hs, n, ds, f, m):
  (+j, (e, c)) = p
  call.at(~limits, f, st, hs, n, ds, j, m, g, e, c, w)

def tree.at(~limits: Cfg.Limits, +f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +m: Nat, g: Named(~limits, st, hs, n, ds), +e: {f == Nt.Fn.tree(j) : Nt.Fn}, o: R.True(Nat.is_eq(m, 1n)), c: A.Is_fun(ds, j), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) ->
  All.takes(~limits, st, hs, n, ds, f, m):
  %Equal.sym(Nt.Fn, f, Nt.Fn.tree(j), e) : All.takes(~limits, st, hs, n, ds, _, m)
  tree.jump(~limits, Gh.bod(El.Book.get(ds, j)), st, hs, n, ds, j, m, g, {==}, Cf.get(ds, j), o, c, (%e : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))); w))

def tree.both(~limits: Cfg.Limits, +f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(~limits, st, hs, n, ds), p: Sigma<&2, &2, List<&2, Word(8n)>, j => R.P3({f == Nt.Fn.tree(j) : Nt.Fn}, R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j))>, w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) ->
  All.takes(~limits, st, hs, n, ds, f, m):
  (+j, (e, (o, c))) = p
  tree.at(~limits, f, st, hs, n, ds, j, m, g, e, o, c, w)

def last.jump(~limits: Cfg.Limits, +f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(~limits, st, hs, n, ds),
  p: N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P3({f == Nt.Fn.tree(j) : Nt.Fn}, R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j))>, R.P2({f == Nt.Fn.rt{Nms.n67()} : Nt.Fn}, R.True(Nat.is_eq(m, 3n)))), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> All.takes(~limits, st, hs, n, ds, f, m):
  match p:
    case (True{}, q): tree.both(~limits, f, st, hs, n, ds, m, g, q, w)
    case (False{}, q): join.both(~limits, f, st, hs, n, ds, m, q)

def other.jump(~limits: Cfg.Limits, +f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(~limits, st, hs, n, ds),
  p: N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P2({f == Nt.Fn.call(j) : Nt.Fn}, A.Calls(~limits, ds, j, m))>,
    N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P3({f == Nt.Fn.tree(j) : Nt.Fn}, R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j))>, R.P2({f == Nt.Fn.rt{Nms.n67()} : Nt.Fn}, R.True(Nat.is_eq(m, 3n))))), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> All.takes(~limits, st, hs, n, ds, f, m):
  match p:
    case (True{}, q): call.both(~limits, f, st, hs, n, ds, m, g, q, w)
    case (False{}, q): last.jump(~limits, f, st, hs, n, ds, m, g, q, w)

def jump.ok(~limits: Cfg.Limits, +f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(~limits, st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Lands(~limits, f, m, Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), ds), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> All.takes(~limits, st, hs, n, ds, f, m):
  match h:
    case (True{}, t): own.both(~limits, f, m, st, hs, n, ds, s, k, g, has, names, t)
    case (False{}, q): other.jump(~limits, f, st, hs, n, ds, m, g, q, w)

def two.ok(+a: Bool, +b: Bool, +c: Bool, -d: Bool, +w: R.True(Bool.and(a, b)), f: R.True(a) -> R.True(c), g: R.True(b) -> R.True(d)) -> R.True(Bool.and(c, d)):
  K.and.i(c, d, f(K.and.l(a, b, w)), g(K.and.r(a, b, w)))

# Fs.Code.jumps takes the three parts from the left
def arm.ok(+a: Bool, +b: Bool, +c: Bool, +i: Bool, +j: Bool, -k: Bool, +w: R.True(Bool.and(a, Bool.and(b, c))), f: R.True(a) -> R.True(i), g: R.True(b) -> R.True(j), h: R.True(c) -> R.True(k)) -> R.True(Bool.and(Bool.and(i, j), k)):
  K.and.i(Bool.and(i, j), k, K.and.i(i, j, f(K.and.l(a, Bool.and(b, c), w)), g(K.and.l(b, c, K.and.r(a, Bool.and(b, c), w)))), h(K.and.r(b, c, K.and.r(a, Bool.and(b, c), w))))

# the jumps of a code find their blocks
def code.ok(~limits: Cfg.Limits, c: Fl.Code, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(~limits, st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Code.land(~limits, c, Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), ds), +w: R.True(H.Code.in(c, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> R.True(Fs.Code.jumps(c, All.blocks(~limits, st, hs, n, ds))):
  match c:
    case Fl.Code.op{+a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Op.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.push{+f, +as, +d}:
      (_, h2) = h
      code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h2, K.and.r(H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), K.and.r(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), w)))
    case Fl.Code.open{+a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.split{_, +a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.unpair{+a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.pair{_, +a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.data{+a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.rfl{+a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.norm{+a, +d}: code.ok(~limits, d, st, hs, n, ds, s, k, g, has, names, h, K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(d, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.mat{+a, _, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), w), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.more{+a, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), w), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.num{_, +a, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), w), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.test{_, _, _, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), w, z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.len{+a, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), w), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.at{+a, _, _, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), w), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.put{+a, _, _, +v, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(v, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Atom.in(v, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))), w)), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.arm{+a, _, _, +x, +l, +y}:
      (i, (o, j)) = h
      arm.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(l, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Fs.Code.jumps(x, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(l, All.blocks(~limits, st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(~limits, st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), Bool.and(H.Code.in(l, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))), w), z => code.ok(~limits, x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(~limits, l, st, hs, n, ds, s, k, g, has, names, o, z), z => code.ok(~limits, y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.jump{+f, +as}: jump.ok(~limits, f, List.length(&2, Fl.Atom, as), st, hs, n, ds, s, k, g, has, names, h, K.and.l(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w))
    case Fl.Code.ret{_}: {==}
    case Fl.Code.eval{_}: {==}
    case Fl.Code.app{_, _, _}: {==}
    case Fl.Code.apply{_, _, _}: {==}
    case Fl.Code.min{_, _}: {==}
    case Fl.Code.stuck{}: {==}

# Blocks
# ------

# the jumps of the blocks bs find their blocks
def All.jumps(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}: True{}
    case Con{b, rest}: Bool.and(Fs.Block.jumps(b, all), All.jumps(rest, all))

# the blocks bs, all of the object of the home def{s, k}
def jumps.ok(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(~limits, st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})),
  +names: R.True(Fs.Blocks.are_of(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Blocks.land(~limits, bs, Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), ds), +w: R.True(H.Blocks.in(bs, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> R.True(All.jumps(bs, All.blocks(~limits, st, hs, n, ds))):
  match bs:
    case Nil{}: {==}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (a, b) = h
      K.and.i(Fs.Code.jumps(c, All.blocks(~limits, st, hs, n, ds)), All.jumps(rest, All.blocks(~limits, st, hs, n, ds)),
        code.ok(~limits, c, st, hs, n, ds, s, k, g, has, names, a, K.and.l(H.Code.in(c, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Blocks.in(rest, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w)),
        jumps.ok(~limits, rest, st, hs, n, ds, s, k, g, has, names, b, K.and.r(H.Code.in(c, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), H.Blocks.in(rest, Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)), w)))

# and Select can write them. The block b stays whole: its size is compared with a large number
def blocks.ok(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +j: R.True(All.jumps(bs, all)), +f: O.Object.fit(bs)) -> R.True(Fs.Blocks.are_ok(bs, all)):
  match bs:
    case Nil{}: {==}
    case Con{+b, +rest}:
      K.and.i(Bool.and(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all)), Fs.Blocks.are_ok(rest, all),
        K.and.i(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), K.and.l(Fl.Block.fits(b, Fs.Room.most()), Pl.Blocks.fit(rest, Fs.Room.most()), f), K.and.l(Fs.Block.jumps(b, all), All.jumps(rest, all), j)),
        blocks.ok(rest, all, K.and.r(Fs.Block.jumps(b, all), All.jumps(rest, all), j), K.and.r(Fl.Block.fits(b, Fs.Room.most()), Pl.Blocks.fit(rest, Fs.Room.most()), f)))

def append.ok(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +a: R.True(Fs.Blocks.are_ok(as, all)), +b: R.True(Fs.Blocks.are_ok(bs, all))) -> R.True(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), all)):
  match as:
    case Nil{}: b
    case Con{+x, +rest}:
      K.and.i(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(List.append(&2, Fl.Block, rest, bs), all), K.and.l(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(rest, all), a), append.ok(rest, bs, all, K.and.r(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(rest, all), a), b))

# the homes that two lists of blocks name
def in.split(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: R.True(H.Blocks.in(List.append(&2, Fl.Block, as, bs), bk, ps))) -> R.P2(R.True(H.Blocks.in(as, bk, ps)), R.True(H.Blocks.in(bs, bk, ps))):
  match as:
    case Nil{}: ({==}, h)
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      Ki.p2.use(R.True(H.Blocks.in(rest, bk, ps)), R.True(H.Blocks.in(bs, bk, ps)), R.P2(R.True(Bool.and(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps))), R.True(H.Blocks.in(bs, bk, ps))),
        in.split(rest, bs, bk, ps, K.and.r(H.Code.in(c, bk, ps), H.Blocks.in(List.append(&2, Fl.Block, rest, bs), bk, ps), h)),
        x => y => (K.and.i(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), K.and.l(H.Code.in(c, bk, ps), H.Blocks.in(List.append(&2, Fl.Block, rest, bs), bk, ps), h), x), y))

# Homes that are there
# --------------------

def or.true(a: Bool, b: Bool, h: R.True(b)) -> R.True(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: h

def con.has(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +g: Nt.Home, -s: Nt.Side, -kn: Bd.Known, +ps: List<&2, Fs.Part>, +h: Nt.Home, a: R.True(Fs.Parts.has(ps, h))) -> R.True(Fs.Parts.has(Bp.Part.con(~limits, m, g, s, kn, ps), h)):
  match m:
    case Some{_}: or.true(Nt.Home.is_eq(g, h), Fs.Parts.has(ps, h), a)
    case None{}: a

def same.has(~limits: Cfg.Limits, -m: Maybe<&2, Bk.Def>, -d: Bk.Def, -g: Nt.Home, -s: Nt.Side, -kn: Bd.Known, -ps: List<&2, Fs.Part>, -h: Nt.Home, e: {m == Some{d} : Maybe<&2, Bk.Def>}, a: {Nt.Home.is_eq(g, h) == True{} : Bool}) -> R.True(Fs.Parts.has(Bp.Part.con(~limits, m, g, s, kn, ps), h)):
  %Equal.sym(Maybe<&2, Bk.Def>, m, Some{d}, e) : R.True(Fs.Parts.has(Bp.Part.con(~limits, _, g, s, kn, ps), h))
  %Equal.sym(Bool, Nt.Home.is_eq(g, h), True{}, a) : R.True(Bool.or(_, Fs.Parts.has(ps, h)))
  {==}

def Home.name(h: Nt.Home) -> List<&2, Word(8n)>:
  match h:
    case Nt.Home.def{_, k}: k
    case Nt.Home.rt{}: Nil{}

def home.name(-s: Nt.Side, -k: List<&2, Word(8n)>, -t: Nt.Side, -j: List<&2, Word(8n)>, e: {Nt.Home.def{s, k} == Nt.Home.def{t, j} : Nt.Home}) -> {k == j : List<&2, Word(8n)>}:
  Equal.cong(Nt.Home, List<&2, Word(8n)>, h => Home.name(h), Nt.Home.def{s, k}, Nt.Home.def{t, j}, e)

def has.if(~limits: Cfg.Limits, b: Bool, +t: Nt.Side, +j: List<&2, Word(8n)>, +rest: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}, +a: {Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}) == b : Bool},
  h: R.True(Bool.or(b, Bp.Homes.has(rest, Nt.Home.def{s, k}))), r: R.True(Bp.Homes.has(rest, Nt.Home.def{s, k})) -> R.True(Fs.Parts.has(Parts.of(~limits, rest, n, ds), Nt.Home.def{s, k}))) -> R.True(Fs.Parts.has(Parts.of(~limits, Con{Nt.Home.def{t, j}, rest}, n, ds), Nt.Home.def{s, k})):
  match b:
    case True{}:
      same.has(~limits, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(ds)), d, Nt.Home.def{t, j}, t, Bd.Known.of(~limits, n, ds), Parts.of(~limits, rest, n, ds), Nt.Home.def{s, k},
        (%Equal.sym(List<&2, Word(8n)>, j, k, home.name(t, j, s, k, Same.home.eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}, a))) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}; e), a)
    case False{}: con.has(~limits, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(ds)), Nt.Home.def{t, j}, t, Bd.Known.of(~limits, n, ds), Parts.of(~limits, rest, n, ds), Nt.Home.def{s, k}, r(h))

# a home of hs that has a def in the book has a part
def has.part(~limits: Cfg.Limits, hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}, h: R.True(Bp.Homes.has(hs, Nt.Home.def{s, k}))) ->
  R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})):
  match hs:
    case Nil{}: h
    case Con{Nt.Home.rt{}, +rest}: has.part(~limits, rest, n, ds, s, k, d, e, h)
    case Con{Nt.Home.def{+t, +j}, +rest}: has.if(~limits, Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), t, j, rest, n, ds, s, k, d, e, {==}, h, z => has.part(~limits, rest, n, ds, s, k, d, e, z))

# All parts
# ---------

# each home of js is one of hs
def Homes.sub(js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>) -> Bool:
  match js:
    case Nil{}: True{}
    case Con{h, rest}: Bool.and(Bp.Homes.has(hs, h), Homes.sub(rest, hs))

def sub.more(js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +g: Nt.Home, +a: R.True(Homes.sub(js, hs))) -> R.True(Homes.sub(js, Con{g, hs})):
  match js:
    case Nil{}: {==}
    case Con{+h, +rest}:
      K.and.i(Bool.or(Nt.Home.is_eq(g, h), Bp.Homes.has(hs, h)), Homes.sub(rest, Con{g, hs}), or.true(Nt.Home.is_eq(g, h), Bp.Homes.has(hs, h), K.and.l(Bp.Homes.has(hs, h), Homes.sub(rest, hs), a)), sub.more(rest, hs, g, K.and.r(Bp.Homes.has(hs, h), Homes.sub(rest, hs), a)))

def or.first(a: Bool, b: Bool, h: R.True(a)) -> R.True(Bool.or(a, b)):
  match a:
    case True{}: {==}
    case False{}: K.ff(R.True(b), h)

def sub.refl(hs: List<&2, Nt.Home>) -> R.True(Homes.sub(hs, hs)):
  match hs:
    case Nil{}: {==}
    case Con{+h, +rest}:
      K.and.i(Bool.or(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h)), Homes.sub(rest, Con{h, rest}), or.first(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h), Same.home.refl(h)), sub.more(rest, rest, h, sub.refl(rest)))

# the object of the home def{s, k}, when k has a def in the book
def home.ok(~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(~limits, st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})),
  +w: R.True(H.Blocks.in(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> R.True(Fs.Blocks.are_ok(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), All.blocks(~limits, st, hs, n, ds))):
  blocks.ok(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), All.blocks(~limits, st, hs, n, ds),
    jumps.ok(~limits, Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), st, hs, n, ds, s, k, g, has, home.named(~limits, Nt.Home.def{s, k}, n, ds),
      Ki.snd(R.True(Fs.Blocks.are_of(Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), A.Blocks.land(~limits, Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), Home.blocks(~limits, Nt.Home.def{s, k}, n, ds), ds), home.good(~limits, Nt.Home.def{s, k}, n, ds)), w),
    home.fit(~limits, Nt.Home.def{s, k}, n, ds, small))

def some.ok(~limits: Cfg.Limits, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +s: Nt.Side, +k: List<&2, Word(8n)>, +d: Bk.Def, +g: Named(~limits, st, hs, n, ds), +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>},
  +has: R.True(Fs.Parts.has(Parts.of(~limits, hs, n, ds), Nt.Home.def{s, k})), w: R.True(H.Blocks.in(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> R.True(Fs.Blocks.are_ok(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), All.blocks(~limits, st, hs, n, ds))):
  %e : R.True(Fs.Blocks.are_ok(Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), All.blocks(~limits, st, hs, n, ds)))
  home.ok(~limits, st, hs, n, ds, small, s, k, g, has, (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, e) : R.True(H.Blocks.in(Side.blocks(~limits, _, s, Bd.Known.of(~limits, n, ds)), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))); w))

def part.ok(~limits: Cfg.Limits, m: Maybe<&2, Bk.Def>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +s: Nt.Side, +k: List<&2, Word(8n)>, +ps: List<&2, Fs.Part>, +g: Named(~limits, st, hs, n, ds), +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m : Maybe<&2, Bk.Def>},
  h: R.True(Bp.Homes.has(hs, Nt.Home.def{s, k})), +w: R.True(H.Blocks.in(Fs.Parts.blocks(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), ps)), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))),
  r: R.True(H.Blocks.in(Fs.Parts.blocks(ps), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))) -> R.True(Fs.Blocks.are_ok(Fs.Parts.blocks(ps), All.blocks(~limits, st, hs, n, ds)))) -> R.True(Fs.Blocks.are_ok(Fs.Parts.blocks(Bp.Part.con(~limits, m, Nt.Home.def{s, k}, s, Bd.Known.of(~limits, n, ds), ps)), All.blocks(~limits, st, hs, n, ds))):
  match m:
    case None{}: r(w)
    case Some{+d}:
      Ki.p2.use(R.True(H.Blocks.in(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), R.True(H.Blocks.in(Fs.Parts.blocks(ps), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))),
        R.True(Fs.Blocks.are_ok(List.append(&2, Fl.Block, Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Fs.Parts.blocks(ps)), All.blocks(~limits, st, hs, n, ds))), in.split(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Fs.Parts.blocks(ps), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds), w),
        x => y => append.ok(Bp.Def.blocks(~limits, Bd.Known.of(~limits, n, ds), s, d), Fs.Parts.blocks(ps), All.blocks(~limits, st, hs, n, ds), some.ok(~limits, st, hs, n, ds, small, s, k, d, g, e, has.part(~limits, hs, n, ds, s, k, d, e, h), x), r(y)))

# the parts of the homes js, which are some of the homes hs of the program
def parts.ok(~limits: Cfg.Limits, js: List<&2, Nt.Home>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +g: Named(~limits, st, hs, n, ds), +h: R.True(Homes.sub(js, hs)), w: R.True(H.Blocks.in(Fs.Parts.blocks(Parts.of(~limits, js, n, ds)), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) ->
  R.True(Fs.Blocks.are_ok(Fs.Parts.blocks(Parts.of(~limits, js, n, ds)), All.blocks(~limits, st, hs, n, ds))):
  match js:
    case Nil{}: {==}
    case Con{Nt.Home.rt{}, +rest}: parts.ok(~limits, rest, st, hs, n, ds, small, g, K.and.r(Bp.Homes.has(hs, Nt.Home.rt{}), Homes.sub(rest, hs), h), w)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.ok(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), st, hs, n, ds, small, s, k, Parts.of(~limits, rest, n, ds), g, {==}, K.and.l(Bp.Homes.has(hs, Nt.Home.def{s, k}), Homes.sub(rest, hs), h), w,
        z => parts.ok(~limits, rest, st, hs, n, ds, small, g, K.and.r(Bp.Homes.has(hs, Nt.Home.def{s, k}), Homes.sub(rest, hs), h), z))

# The start
# ---------
#
# The first block pushes a frame that gives the input to main, and then comes main: a
# function, a code to run, or nothing.

def Main() -> List<&2, Word(8n)>:
  Pg.Program.name.main()

# the blocks that start a program whose main has the signature g
def Start.of(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) -> List<&2, Fl.Block>:
  Fa.Start.flat(Rt.Rt.start(), ns, Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}], Cd.Code.cut{[Cd.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Main(), g))}})

def Start.infos(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>) -> Nm.Trie<Fc.Info>:
  Bd.Scope.infos(Bd.Scope.of(~limits, [Main()], W.Defs.ifaces(~limits, ds)))

def start.names(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>) -> R.True(Fs.Blocks.are_of(Start.of(g, ns), Nt.Home.rt{}, Fs.Prog.start())):
  match g:
    case None{}: {==}
    case Some{Nv.Sig.run{}}: {==}
    case Some{Nv.Sig.fun{_}}: {==}

def start.takes(~limits: Cfg.Limits, g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>) -> All.takes(~limits, Start.of(g, ns), hs, n, ds, Nt.Fn.rt{Fs.Prog.start()}, 1n):
  match g:
    case None{}: {==}
    case Some{Nv.Sig.run{}}: {==}
    case Some{Nv.Sig.fun{_}}: {==}

def start.fit(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>) -> O.Object.fit(Start.of(g, ns)):
  match g:
    case None{}: {==}
    case Some{Nv.Sig.run{}}: {==}
    case Some{Nv.Sig.fun{_}}: {==}

# a main that is no function: the first block jumps to its code
def start.run(~limits: Cfg.Limits, +ns: Nm.Trie<Fc.Info>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, g: Named(~limits, Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds), e: {Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)) == Some{Nv.Sig.run{}} : Maybe<&2, Nv.Sig>},
  +w: R.True(H.Blocks.in(Start.of(Some{Nv.Sig.run{}}, ns), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> R.True(All.jumps(Start.of(Some{Nv.Sig.run{}}, ns), All.blocks(~limits, Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds))):
  +f = H.Fn.in(Nt.Fn.call(Main()), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))
  K.and.i(Fs.Block.takes(Fl.Block.find(All.blocks(~limits, Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds), Nt.Fn.call(Main())), 0n), True{},
    call.jump(~limits, Gh.bod(El.Book.get(ds, Main())), Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds, Main(), 0n, g, {==}, Cf.get(ds, Main()), A.run.takes(~limits, ds, Main(), (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)), Some{Nv.Sig.run{}}, e) : R.True(Pl.Sig.is_run(_)); {==})),
      K.and.l(f, True{}, K.and.l(Bool.and(f, True{}), True{}, w))), {==})

def start.jumps(~limits: Cfg.Limits, g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, a: Named(~limits, Start.of(g, ns), hs, n, ds), e: {Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)) == g : Maybe<&2, Nv.Sig>},
  w: R.True(H.Blocks.in(Start.of(g, ns), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)))) -> R.True(All.jumps(Start.of(g, ns), All.blocks(~limits, Start.of(g, ns), hs, n, ds))):
  match g:
    case None{}: {==}
    case Some{Nv.Sig.run{}}: start.run(~limits, ns, hs, n, ds, a, e, w)
    case Some{Nv.Sig.fun{_}}: {==}

# The law
# -------

def prog.of(~limits: Cfg.Limits, +g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +a: Named(~limits, Start.of(g, ns), hs, n, ds), e: {Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)) == g : Maybe<&2, Nv.Sig>},
  w: R.P2(R.True(H.Blocks.in(Start.of(g, ns), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))), R.True(H.Blocks.in(Fs.Parts.blocks(Parts.of(~limits, hs, n, ds)), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds))))) -> R.True(Fs.Prog.is_ok.of(Start.of(g, ns), Parts.of(~limits, hs, n, ds), All.blocks(~limits, Start.of(g, ns), hs, n, ds))):
  (x, y) = w
  +st = Start.of(g, ns)
  +ps = Parts.of(~limits, hs, n, ds)
  +all = All.blocks(~limits, st, hs, n, ds)
  +i = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
  +j = Fs.Parts.are_named(ps)
  +k = Fs.Block.takes(Fl.Block.find(all, Nt.Fn.rt{Fs.Prog.start()}), 1n)
  K.and.i(Bool.and(Bool.and(i, j), k), Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), all), K.and.i(Bool.and(i, j), k, K.and.i(i, j, Ki.fst(R.True(i), R.True(j), a), Ki.snd(R.True(i), R.True(j), a)), start.takes(~limits, g, ns, hs, n, ds)),
    append.ok(st, Fs.Parts.blocks(ps), all, blocks.ok(st, all, start.jumps(~limits, g, ns, hs, n, ds, a, e, x), start.fit(g, ns)), parts.ok(~limits, hs, st, hs, n, ds, small, a, sub.refl(hs), y)))

def law.of(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(~limits, n, ds, hs)) -> {Fs.Prog.is_ok(Bp.Book.prog(~limits, n, ds, hs)) == True{} : Bool}:
  +g = Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds))
  +once = Bp.Homes.are_once(hs)
  +closed = Bp.Prog.is_closed(Bp.Book.prog(~limits, n, ds, hs), Bd.Defs.of(ds))
  prog.of(~limits, g, Start.infos(~limits, ds), hs, n, ds, small, (start.names(g, Start.infos(~limits, ds)), parts.named(~limits, hs, n, ds, K.and.l(once, closed, ok))), {==},
    in.split(Start.of(g, Start.infos(~limits, ds)), Fs.Parts.blocks(Parts.of(~limits, hs, n, ds)), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds),
      (%H.blocks.in(List.append(&2, Fl.Block, Start.of(g, Start.infos(~limits, ds)), Fs.Parts.blocks(Parts.of(~limits, hs, n, ds))), Bd.Defs.of(ds), Parts.of(~limits, hs, n, ds)) : R.True(_); K.and.r(once, closed, ok))))

def Bp.prog.is_ok(limits, n, ds, small, hs, ok):
  law.of(~limits, n, ds, small, hs, ok)
