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
import ../../../Shared/proofs/split.bend as By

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

def none.term(-G: Type, -v: Bk.Term, e: {None{} == Some{v} : Maybe<Bk.Term>}) -> G:
  K.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => {\{Some: _ => True{}; \{None: False{}; \{}}} : @m2: Maybe<Bk.Term> -> Bool}(m), None{}, Some{v}, e))

def units.le(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Pl.Term.units(v), Bp.Book.nodes(ds)):
  match ds:
    case Nil{}:
      none.term(Ki.Le(Pl.Term.units(v), 0n), v, e)
    case Con{Bk.Def{+n, +S, +w, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), hit => @e2: {Gh.bod(El.Book.get.if(hit, Bk.Def{n, S, w, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Term.units(v), 1n+Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest))), e2 => (%Equal.cong(Maybe<Bk.Term>, Bk.Term, z2 => term.or(z2, v), Some{w}, Some{v}, e2) : Ki.Le(Pl.Term.units(_), 1n+Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest))); Ki.le.up(Pl.Term.units(w), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), Ki.le.trans(Pl.Term.units(w), Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), Ki.le.after(Pl.Term.units(S), Pl.Term.units(w)), le.before(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest))))), e2 => Ki.le.up(Pl.Term.units(v), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), Ki.le.trans(Pl.Term.units(v), Bp.Book.nodes(rest), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), units.le(rest, k, v, e2), Ki.le.after(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)))))(e)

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

# each object of a book is good
def home.good(h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> O.Object.good(Home.blocks(h, n, ds), h, ds):
  match h:
    case Nt.Home.def{+s, +k}:
      {\{Some: +v => +e2 => +g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, g2) : O.Object.good(Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, ds); T.side.good(s, n, ds, k, v, e2, g2)); \{None: +e2 => +g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), None{}, g2) : O.Object.good(Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, ds); ({==}, Unit{})); \{}}} : @m2: Maybe<Bk.Term> -> @+e2: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> @+g2: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(m2, k) : Maybe<&2, Bk.Def>} -> O.Object.good(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, ds)}(Gh.bod(El.Book.get(ds, k)), {==}, Cf.get(ds, k))
    case Nt.Home.rt{}:
      ({==}, Unit{})

# its blocks have the names of their places
def home.named(+h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> R.True(Fs.Blocks.are_of(Home.blocks(h, n, ds), h, 0n)):
  Ki.fst(R.True(Fs.Blocks.are_of(Home.blocks(h, n, ds), h, 0n)), A.Blocks.land(Home.blocks(h, n, ds), Home.blocks(h, n, ds), ds), home.good(h, n, ds))

# Parts
# -----

# the parts of the homes hs in the program of ds
def Parts.of(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds))

def parts.none(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +e: {Bp.Homes.has(hs, h) == False{} : Bool}) -> {Fs.Parts.has(Parts.of(hs, n, ds), h) == False{} : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      Ki.p2.use({Nt.Home.is_eq(Nt.Home.def{s, k}, h) == False{} : Bool}, {Bp.Homes.has(rest, h) == False{} : Bool}, {Fs.Parts.has(Parts.of(hs, n, ds), h) == False{} : Bool}, P.or.false(Nt.Home.is_eq(Nt.Home.def{s, k}, h), Bp.Homes.has(rest, h), e),
        a => b => By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m => {Fs.Parts.has(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), h) == False{} : Bool}, parts.none(rest, n, ds, h, b), _ => (%Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{s, k}, h), False{}, a) : {Bool.or(_, Fs.Parts.has(Parts.of(rest, n, ds), h)) == False{} : Bool}; parts.none(rest, n, ds, h, b))))
    case Con{Nt.Home.rt{}, +rest}:
      parts.none(rest, n, ds, h, Ki.snd({Nt.Home.is_eq(Nt.Home.rt{}, h) == False{} : Bool}, {Bp.Homes.has(rest, h) == False{} : Bool}, P.or.false(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), e)))

# the parts have the names of their homes
def parts.named(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +once: R.True(Bp.Homes.are_once(hs))) -> R.True(Fs.Parts.are_named(Parts.of(hs, n, ds))):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m => @b: R.True(Fs.Blocks.are_of(Side.blocks(m, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, 0n)) -> R.True(Fs.Parts.are_named(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds)))), b => parts.named(rest, n, ds, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once)), +d => b => (%Equal.sym(Bool, Fs.Parts.has(Parts.of(rest, n, ds), Nt.Home.def{s, k}), False{}, parts.none(rest, n, ds, Nt.Home.def{s, k}, P.not.false(Bp.Homes.has(rest, Nt.Home.def{s, k}), K.and.l(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once)))) : R.True(Bool.and(Bool.and(Bool.not(_), Fs.Blocks.are_of(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Nt.Home.def{s, k}, 0n)), Fs.Parts.are_named(Parts.of(rest, n, ds)))); K.and.i(Fs.Blocks.are_of(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Nt.Home.def{s, k}, 0n), Fs.Parts.are_named(Parts.of(rest, n, ds)), b, parts.named(rest, n, ds, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.def{s, k})), Bp.Homes.are_once(rest), once)))))(home.named(Nt.Home.def{s, k}, n, ds))
    case Con{Nt.Home.rt{}, +rest}:
      parts.named(rest, n, ds, K.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), once))

# The blocks of a part
# --------------------

def Same(-cs: List<&2, Fl.Block>, -h: Nt.Home, -n: Nat, -ds: List<&2, Bk.Def>) -> Data:
  {cs == Home.blocks(h, n, ds) : List<&2, Fl.Block>}

# a part of the home h has the blocks of h
def has.same(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, -h: Nt.Home, -cs: List<&2, Fl.Block>, g: P.Has(Parts.of(hs, n, ds), h, cs)) -> Same(cs, h, n, ds):
  match hs:
    case Nil{}:
      Empty.absurd(Same(cs, h, n, ds), g)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      {\{None: e2 => g3 => has.same(rest, n, ds, h, cs, g3); \{Some: +d => e2 => \{Tuple: \{True: \{Tuple: a => b => (%a : Same(cs, _, n, ds); %b : Same(_, Nt.Home.def{s, k}, n, ds); %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, e2) : {Bp.Def.blocks(Bd.Known.of(n, ds), s, d) == Side.blocks(_, s, Bd.Known.of(n, ds)) : List<&2, Fl.Block>}; {==}); \{}}; \{False: g2 => has.same(rest, n, ds, h, cs, g2); \{}}}; \{}}; \{}}} : @m2: Maybe<&2, Bk.Def> -> @e2: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == m2 : Maybe<&2, Bk.Def>} -> @g3: P.Has(Bp.Part.con(m2, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), h, cs) -> Same(cs, h, n, ds)}(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), {==}, g)
    case Con{Nt.Home.rt{}, +rest}:
      has.same(rest, n, ds, h, cs, g)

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
    {==}, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Fl.Block.find(ps, f), Fl.Block.find(Home.blocks(Nt.Home.def{s, k}, n, ds), f), P.find.skip(st, ps, f, P.find.other(st, Nt.Home.rt{}, Fs.Prog.start(), Nt.Home.def{s, k}, u, {==}, start)), {\{Tuple: +cs => \{Tuple: g => e => (%has.same(hs, n, ds, Nt.Home.def{s, k}, cs, g) : {Fl.Block.find(Fs.Parts.blocks(Parts.of(hs, n, ds)), Nt.Home.fn(Nt.Home.def{s, k}, u)) == Fl.Block.find(_, Nt.Home.fn(Nt.Home.def{s, k}, u)) : Maybe<&2, Fl.Block>}; e); \{}}; \{}} : @a2: P.At(Parts.of(hs, n, ds), Nt.Home.def{s, k}, u) -> {Fl.Block.find(Fs.Parts.blocks(Parts.of(hs, n, ds)), Nt.Home.fn(Nt.Home.def{s, k}, u)) == Fl.Block.find(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.fn(Nt.Home.def{s, k}, u)) : Maybe<&2, Fl.Block>}}(P.parts.find(Parts.of(hs, n, ds), Nt.Home.def{s, k}, u, has, named))))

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

# a block of the object cs has a name of its home
def own.name(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, -m: Nat, +a: R.True(Fs.Blocks.are_of(cs, h, i)), t: O.Takes(cs, f, m)) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>:
  match cs:
    case Nil{}:
      K.ff(Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>, t)
    case Con{+b, +rest}:
      By.bool.of(Fl.Block.is_at(b, f), hit => @t2: R.True(Fs.Block.takes(Fl.Block.find.if(hit, b, z => Fl.Block.find(rest, f)), m)) -> Sigma<&2, &2, Nat, u2 => {Nt.Home.fn(h, u2) == f : Nt.Fn}>, e => t2 => (i, L.same.name(b, Nt.Home.fn(h, i), f, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), a), e)), e => t2 => own.name(rest, h, 1n+i, f, m, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), a), t2))(t)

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

def jump.ok(+f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Lands(f, m, Home.blocks(Nt.Home.def{s, k}, n, ds), ds), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, f, m):
  match h:
    case (True{}, +t):
      {\{Tuple: +i => +e => (%e : All.takes(st, hs, n, ds, _, m); def.takes(st, hs, n, ds, s, k, i, m, g, has, (%Equal.sym(Nt.Fn, Nt.Home.fn(Nt.Home.def{s, k}, i), f, e) : O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), _, m); t))); \{}} : @u2: Sigma<&2, &2, Nat, u2 => {Nt.Home.fn(Nt.Home.def{s, k}, u2) == f : Nt.Fn}> -> All.takes(st, hs, n, ds, f, m)}(own.name(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n, f, m, names, t))
    case (False{}, q):
      match q:
        case (True{}, q5):
          (+j2, q2) = q5
          (+e5, c) = q2
          %Equal.sym(Nt.Fn, f, Nt.Fn.call(j2), e5) : All.takes(st, hs, n, ds, _, m)
          call.jump(Gh.bod(El.Book.get(ds, j2)), st, hs, n, ds, j2, m, g, {==}, Cf.get(ds, j2), c, (%e5 : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(hs, n, ds))); w))
        case (False{}, q5):
          match q5:
            case (True{}, q4):
              (+j22, q3) = q4
              (+e3, r) = q3
              (o2, c2) = r
              %Equal.sym(Nt.Fn, f, Nt.Fn.tree(j22), e3) : All.takes(st, hs, n, ds, _, m)
              {\{None: +e2 => +b2 => K.ff(All.takes(st, hs, n, ds, Nt.Fn.tree(j22), m), (%Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, j22, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, j22))), None{}, Sg.sig.get(ds, j22), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, z => Sg.sgm(z), Gh.bod(El.Book.get(ds, j22)), None{}, e2)) : R.True(Pl.Sig.is_fun(_)); c2)); \{Some: +v => +e2 => +b2 => def.takes(st, hs, n, ds, Nt.Side.tree{}, j22, 0n, m, g, known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, j22, Bd.Defs.of(ds))), Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{Nt.Side.tree{}, j22}), Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, j22, Bd.Defs.of(ds)), Some{Cf.core(j22, v)}, b2), (%e3 : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(hs, n, ds))); w)), (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j22, Bd.Defs.of(ds)), Some{Cf.core(j22, v)}, b2) : O.Takes(Side.blocks(_, Nt.Side.tree{}, Bd.Known.of(n, ds)), Nt.Fn.tree(j22), m); (%Equal.sym(Nat, m, 1n, Nu.eq.nat(m, 1n, o2)) : O.Takes(Bp.Def.blocks(Bd.Known.of(n, ds), Nt.Side.tree{}, Cf.core(j22, v)), Nt.Fn.tree(j22), _); T.tree.takes(n, ds, j22, v, e2, c2)))); \{}}} : @q22: Maybe<Bk.Term> -> @+e2: {Gh.bod(El.Book.get(ds, j22)) == q22 : Maybe<Bk.Term>} -> @+b2: {Nm.Trie.get(Bk.Def, j22, Bd.Defs.of(ds)) == Cf.core.of(q22, j22) : Maybe<&2, Bk.Def>} -> All.takes(st, hs, n, ds, Nt.Fn.tree(j22), m)}(Gh.bod(El.Book.get(ds, j22)), {==}, Cf.get(ds, j22))
            case (False{}, q4):
              (e4, o) = q4
              %Equal.sym(Nt.Fn, f, Nt.Fn.rt{67n}, e4) : All.takes(st, hs, n, ds, _, m)
              %Equal.sym(Nat, m, 3n, Nu.eq.nat(m, 3n, o)) : All.takes(st, hs, n, ds, Nt.Fn.rt{67n}, _)
              {==}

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
    case Fl.Code.test{_, _, _, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), w, z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.len{+a, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.at{+a, _, _, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.put{+a, _, _, +v, +x, +y}:
      (i, j) = h
      two.ok(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K.and.r(H.Atom.in(v, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds))), K.and.r(H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Atom.in(v, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(H.Code.in(x, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Code.in(y, Bd.Defs.of(ds), Parts.of(hs, n, ds)))), w)), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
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

# Blocks
# ------

# the jumps of the blocks bs find their blocks
def All.jumps(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Fs.Block.jumps(b, all), All.jumps(rest, all))

# the blocks bs, all of the object of the home def{s, k}
def jumps.ok(bs: List<&2, Fl.Block>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})),
  +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Blocks.land(bs, Home.blocks(Nt.Home.def{s, k}, n, ds), ds), +w: R.True(H.Blocks.in(bs, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> R.True(All.jumps(bs, All.blocks(st, hs, n, ds))):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (a, b) = h
      K.and.i(Fs.Code.jumps(c, All.blocks(st, hs, n, ds)), All.jumps(rest, All.blocks(st, hs, n, ds)),
        code.ok(c, st, hs, n, ds, s, k, g, has, names, a, K.and.l(H.Code.in(c, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Blocks.in(rest, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w)),
        jumps.ok(rest, st, hs, n, ds, s, k, g, has, names, b, K.and.r(H.Code.in(c, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Blocks.in(rest, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w)))

# and Select can write them. The block b stays whole: its size is compared with a large number
def blocks.ok(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +j: R.True(All.jumps(bs, all)), +f: O.Object.fit(bs)) -> R.True(Fs.Blocks.are_ok(bs, all)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Bool.and(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all)), Fs.Blocks.are_ok(rest, all),
        K.and.i(Fl.Block.fits(b, Fs.Room.most()), Fs.Block.jumps(b, all), K.and.l(Fl.Block.fits(b, Fs.Room.most()), Pl.Blocks.fit(rest, Fs.Room.most()), f), K.and.l(Fs.Block.jumps(b, all), All.jumps(rest, all), j)),
        blocks.ok(rest, all, K.and.r(Fs.Block.jumps(b, all), All.jumps(rest, all), j), K.and.r(Fl.Block.fits(b, Fs.Room.most()), Pl.Blocks.fit(rest, Fs.Room.most()), f)))

def append.ok(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +a: R.True(Fs.Blocks.are_ok(as, all)), +b: R.True(Fs.Blocks.are_ok(bs, all))) -> R.True(Fs.Blocks.are_ok(List.append(&2, Fl.Block, as, bs), all)):
  match as:
    case Nil{}:
      b
    case Con{+x, +rest}:
      K.and.i(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(List.append(&2, Fl.Block, rest, bs), all), K.and.l(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(rest, all), a), append.ok(rest, bs, all, K.and.r(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(rest, all), a), b))

# the homes that two lists of blocks name
def in.split(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: R.True(H.Blocks.in(List.append(&2, Fl.Block, as, bs), bk, ps))) -> R.P2(R.True(H.Blocks.in(as, bk, ps)), R.True(H.Blocks.in(bs, bk, ps))):
  match as:
    case Nil{}:
      ({==}, h)
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      Ki.p2.use(R.True(H.Blocks.in(rest, bk, ps)), R.True(H.Blocks.in(bs, bk, ps)), R.P2(R.True(Bool.and(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps))), R.True(H.Blocks.in(bs, bk, ps))),
        in.split(rest, bs, bk, ps, K.and.r(H.Code.in(c, bk, ps), H.Blocks.in(List.append(&2, Fl.Block, rest, bs), bk, ps), h)),
        x => y => (K.and.i(H.Code.in(c, bk, ps), H.Blocks.in(rest, bk, ps), K.and.l(H.Code.in(c, bk, ps), H.Blocks.in(List.append(&2, Fl.Block, rest, bs), bk, ps), h), x), y))

# Homes that are there
# --------------------

def or.true(a: Bool, b: Bool, h: R.True(b)) -> R.True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# a home of hs that has a def in the book has a part
def has.part(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, +e: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}, h: R.True(Bp.Homes.has(hs, Nt.Home.def{s, k}))) ->
  R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})):
  match hs:
    case Nil{}:
      h
    case Con{Nt.Home.rt{}, +rest}:
      has.part(rest, n, ds, s, k, d, e, h)
    case Con{Nt.Home.def{+t, +j}, +rest}:
      By.bool.of(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), b => @h2: R.True(Bool.or(b, Bp.Homes.has(rest, Nt.Home.def{s, k}))) -> R.True(Fs.Parts.has(Parts.of(Con{Nt.Home.def{t, j}, rest}, n, ds), Nt.Home.def{s, k})), +a => h2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(ds)), Some{d}, (%Equal.sym(List<&2, Word(8n)>, j, k, Equal.cong(Nt.Home, List<&2, Word(8n)>, h3 => {\{Nt.Home.def: _ => k2 => k2; \{Nt.Home.rt: Nil{}; \{}}} : @h22: Nt.Home -> List<&2, Word(8n)>}(h3), Nt.Home.def{t, j}, Nt.Home.def{s, k}, P.home.eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}, a))) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}; e)) : R.True(Fs.Parts.has(Bp.Part.con(_, Nt.Home.def{t, j}, t, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), Nt.Home.def{s, k})); %Equal.sym(Bool, Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), True{}, a) : R.True(Bool.or(_, Fs.Parts.has(Parts.of(rest, n, ds), Nt.Home.def{s, k}))); {==}), +a => +h2 => By.maybe(Bk.Def, Nm.Trie.get(Bk.Def, j, Bd.Defs.of(ds)), m => R.True(Fs.Parts.has(Bp.Part.con(m, Nt.Home.def{t, j}, t, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), Nt.Home.def{s, k})), has.part(rest, n, ds, s, k, d, e, h2), _ => or.true(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), Fs.Parts.has(Parts.of(rest, n, ds), Nt.Home.def{s, k}), has.part(rest, n, ds, s, k, d, e, h2))))(h)

# All parts
# ---------

# each home of js is one of hs
def Homes.sub(js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{h, rest}:
      Bool.and(Bp.Homes.has(hs, h), Homes.sub(rest, hs))

def sub.more(js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +g: Nt.Home, +a: R.True(Homes.sub(js, hs))) -> R.True(Homes.sub(js, Con{g, hs})):
  match js:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      K.and.i(Bool.or(Nt.Home.is_eq(g, h), Bp.Homes.has(hs, h)), Homes.sub(rest, Con{g, hs}), or.true(Nt.Home.is_eq(g, h), Bp.Homes.has(hs, h), K.and.l(Bp.Homes.has(hs, h), Homes.sub(rest, hs), a)), sub.more(rest, hs, g, K.and.r(Bp.Homes.has(hs, h), Homes.sub(rest, hs), a)))

def sub.refl(hs: List<&2, Nt.Home>) -> R.True(Homes.sub(hs, hs)):
  match hs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      K.and.i(Bool.or(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h)), Homes.sub(rest, hs), By.bool(Nt.Home.is_eq(h, h), a => @h2: R.True(a) -> R.True(Bool.or(a, Bp.Homes.has(rest, h))), h2 => {==}, h2 => K.ff(R.True(Bp.Homes.has(rest, h)), h2))({\{Nt.Home.def: +s => +k => K.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{}, K.and.l(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(0n, 0n), O.fn.refl(Nt.Fn.def{s, k, 0n})), {==}); \{Nt.Home.rt: {==}; \{}}} : @h3: Nt.Home -> R.True(Nt.Home.is_eq(h3, h3))}(h)), sub.more(rest, rest, h, sub.refl(rest)))

# the parts of the homes js, which are some of the homes hs of the program
def parts.ok(js: List<&2, Nt.Home>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +g: Named(st, hs, n, ds), +h: R.True(Homes.sub(js, hs)), w: R.True(H.Blocks.in(Fs.Parts.blocks(Parts.of(js, n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  R.True(Fs.Blocks.are_ok(Fs.Parts.blocks(Parts.of(js, n, ds)), All.blocks(st, hs, n, ds))):
  match js:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      parts.ok(rest, st, hs, n, ds, small, g, K.and.r(Bp.Homes.has(hs, Nt.Home.rt{}), Homes.sub(rest, hs), h), w)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      By.maybe.of(Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), m => @+w2: R.True(H.Blocks.in(Fs.Parts.blocks(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds))), Bd.Defs.of(ds), Parts.of(hs, n, ds))) -> R.True(Fs.Blocks.are_ok(Fs.Parts.blocks(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds))), All.blocks(st, hs, n, ds))), +e => +w2 => parts.ok(rest, st, hs, n, ds, small, g, K.and.r(Bp.Homes.has(hs, Nt.Home.def{s, k}), Homes.sub(rest, hs), h), w2), +d => +e => +w2 => Ki.p2.use(R.True(H.Blocks.in(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Bd.Defs.of(ds), Parts.of(hs, n, ds))), R.True(H.Blocks.in(Fs.Parts.blocks(Parts.of(rest, n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds))), R.True(Fs.Blocks.are_ok(List.append(&2, Fl.Block, Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Fs.Parts.blocks(Parts.of(rest, n, ds))), All.blocks(st, hs, n, ds))), in.split(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Fs.Parts.blocks(Parts.of(rest, n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds), w2), x => y => append.ok(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), Fs.Parts.blocks(Parts.of(rest, n, ds)), All.blocks(st, hs, n, ds), (%e : R.True(Fs.Blocks.are_ok(Side.blocks(_, s, Bd.Known.of(n, ds)), All.blocks(st, hs, n, ds))); blocks.ok(Home.blocks(Nt.Home.def{s, k}, n, ds), All.blocks(st, hs, n, ds), jumps.ok(Home.blocks(Nt.Home.def{s, k}, n, ds), st, hs, n, ds, s, k, g, has.part(hs, n, ds, s, k, d, e, K.and.l(Bp.Homes.has(hs, Nt.Home.def{s, k}), Homes.sub(rest, hs), h)), home.named(Nt.Home.def{s, k}, n, ds), Ki.snd(R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), A.Blocks.land(Home.blocks(Nt.Home.def{s, k}, n, ds), Home.blocks(Nt.Home.def{s, k}, n, ds), ds), home.good(Nt.Home.def{s, k}, n, ds)), (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{d}, e) : R.True(H.Blocks.in(Side.blocks(_, s, Bd.Known.of(n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds))); x)), {\{Nt.Home.def: +s2 => +k2 => {\{Some: +v => e2 => +g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k2, Bd.Defs.of(ds)), Some{Cf.core(k2, v)}, g2) : O.Object.fit(Side.blocks(_, s2, Bd.Known.of(n, ds))); T.side.fit(s2, n, ds, k2, v, g2, lt.of(Pl.Term.units(Pl.Def.term(Cf.core(k2, v))), Bp.Book.nodes(ds), U32.to_nat(33554432), units.le(ds, k2, v, e2), (%small : {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == _ : Bool}; {==})))); \{None: e2 => +g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k2, Bd.Defs.of(ds)), None{}, g2) : O.Object.fit(Side.blocks(_, s2, Bd.Known.of(n, ds))); {==}); \{}}} : @m2: Maybe<Bk.Term> -> @e2: {Gh.bod(El.Book.get(ds, k2)) == m2 : Maybe<Bk.Term>} -> @+g2: {Nm.Trie.get(Bk.Def, k2, Bd.Defs.of(ds)) == Cf.core.of(m2, k2) : Maybe<&2, Bk.Def>} -> O.Object.fit(Home.blocks(Nt.Home.def{s2, k2}, n, ds))}(Gh.bod(El.Book.get(ds, k2)), {==}, Cf.get(ds, k2)); \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> O.Object.fit(Home.blocks(h2, n, ds))}(Nt.Home.def{s, k}))), parts.ok(rest, st, hs, n, ds, small, g, K.and.r(Bp.Homes.has(hs, Nt.Home.def{s, k}), Homes.sub(rest, hs), h), y))))(w)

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

def Start.infos(+ds: List<&2, Bk.Def>) -> Nm.Trie<Fc.Info>:
  Bd.Scope.infos(Bd.Scope.of([Main()], W.Defs.ifaces(ds)))

def start.names(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>) -> R.True(Fs.Blocks.are_of(Start.of(g, ns), Nt.Home.rt{}, Fs.Prog.start())):
  match g:
    case None{}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.fun{_}}:
      {==}

def start.fit(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>) -> O.Object.fit(Start.of(g, ns)):
  match g:
    case None{}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.fun{_}}:
      {==}

# The law
# -------

def prog.of(+g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +a: Named(Start.of(g, ns), hs, n, ds), e: {Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)) == g : Maybe<&2, Nv.Sig>},
  w: R.P2(R.True(H.Blocks.in(Start.of(g, ns), Bd.Defs.of(ds), Parts.of(hs, n, ds))), R.True(H.Blocks.in(Fs.Parts.blocks(Parts.of(hs, n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds))))) -> R.True(Fs.Prog.is_ok.of(Start.of(g, ns), Parts.of(hs, n, ds), All.blocks(Start.of(g, ns), hs, n, ds))):
  (x, y) = w
  +st = Start.of(g, ns)
  +ps = Parts.of(hs, n, ds)
  +all = All.blocks(st, hs, n, ds)
  +i = Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start())
  +j = Fs.Parts.are_named(ps)
  +k = Fs.Block.takes(Fl.Block.find(all, Nt.Fn.rt{Fs.Prog.start()}), 1n)
  K.and.i(Bool.and(Bool.and(i, j), k), Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), all), K.and.i(Bool.and(i, j), k, K.and.i(i, j, Ki.fst(R.True(i), R.True(j), a), Ki.snd(R.True(i), R.True(j), a)), {\{None: {==}; \{Some: \{Nv.Sig.run: {==}; \{Nv.Sig.fun: _ => {==}; \{}}}; \{}}} : @g2: Maybe<&2, Nv.Sig> -> All.takes(Start.of(g2, ns), hs, n, ds, Nt.Fn.rt{Fs.Prog.start()}, 1n)}(g)),
    append.ok(st, Fs.Parts.blocks(ps), all, blocks.ok(st, all, {\{None: a2 => e2 => w2 => {==}; \{Some: \{Nv.Sig.run: a2 => e2 => w2 => (+f = H.Fn.in(Nt.Fn.call(Main()), Bd.Defs.of(ds), Parts.of(hs, n, ds)); K.and.i(Fs.Block.takes(Fl.Block.find(All.blocks(Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds), Nt.Fn.call(Main())), 0n), True{}, call.jump(Gh.bod(El.Book.get(ds, Main())), Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds, Main(), 0n, a2, {==}, Cf.get(ds, Main()), A.run.takes(ds, Main(), (%Equal.sym(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)), Some{Nv.Sig.run{}}, e2) : R.True(Pl.Sig.is_run(_)); {==})), K.and.l(f, True{}, K.and.l(Bool.and(f, True{}), True{}, w2))), {==})); \{Nv.Sig.fun: _ => a2 => e2 => w2 => {==}; \{}}}; \{}}} : @g3: Maybe<&2, Nv.Sig> -> @a2: Named(Start.of(g3, ns), hs, n, ds) -> @e2: {Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)) == g3 : Maybe<&2, Nv.Sig>} -> @w2: R.True(H.Blocks.in(Start.of(g3, ns), Bd.Defs.of(ds), Parts.of(hs, n, ds))) -> R.True(All.jumps(Start.of(g3, ns), All.blocks(Start.of(g3, ns), hs, n, ds)))}(g, a, e, x), start.fit(g, ns)), parts.ok(hs, st, hs, n, ds, small, a, sub.refl(hs), y)))

def law.of(+n: Nat, +ds: List<&2, Bk.Def>, +small: {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}, +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs)) -> {Fs.Prog.is_ok(Bp.Book.prog(n, ds, hs)) == True{} : Bool}:
  +g = Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds))
  +once = Bp.Homes.are_once(hs)
  +closed = Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), Bd.Defs.of(ds))
  prog.of(g, Start.infos(ds), hs, n, ds, small, (start.names(g, Start.infos(ds)), parts.named(hs, n, ds, K.and.l(once, closed, ok))), {==},
    in.split(Start.of(g, Start.infos(ds)), Fs.Parts.blocks(Parts.of(hs, n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds),
      (%H.blocks.in(List.append(&2, Fl.Block, Start.of(g, Start.infos(ds)), Fs.Parts.blocks(Parts.of(hs, n, ds))), Bd.Defs.of(ds), Parts.of(hs, n, ds)) : R.True(_); K.and.r(once, closed, ok))))

def Bp.prog.is_ok(n, ds, small, hs, ok):
  law.of(n, ds, small, hs, ok)
