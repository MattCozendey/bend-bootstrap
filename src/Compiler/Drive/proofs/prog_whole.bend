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
import ./code_kit.bend as Ki
import ./call_defs.bend as Cf
import ./prog_homes.bend as H
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_land.bend as A
import ./prog_opt.bend as O
import ./prog_part.bend as T
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/bools.bend as Bo
import ../impl.bend as Imp
import ./prog_ctx.bend as Pro
import ../../Flat/proofs/whole_plain.bend as Who
import ../../Build/proofs/whole.bend as Who2
import ./terms.bend as Te
import ../../Spirv/Build/proofs/terms.bend as Te2
import ../../Select/proofs/terms.bend as Te3
import ../../Naive/proofs/terms.bend as Te4
import ../../Wasm/Build/proofs/terms.bend as Te5
import ../../Flat/proofs/terms.bend as Te6
import ./val_num.bend as Nu
import ./val_kit.bend as K

# Sizes
# -----

def lt.of(a: Nat, b: Nat, m: Nat, h: Ki.Le(a, b), g: K1.Yes(Nat.is_lt(b, m))) -> K1.Yes(Nat.is_lt(a, m)):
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
      K1.ff(K1.Yes(Nat.is_lt(1n+p, m)), h)
    case 1n+_ 1n+_ 0n:
      g
    case 1n+p 1n+q 1n+r:
      lt.of(p, q, r, h, g)

def term.or(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      d

def none.term(-G: Type, -v: Bk.Term, e: {None{} == Some{v} : Maybe<Bk.Term>}) -> G:
  K1.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, m => {\{Some: _ => True{}; \{None: False{}; \{}}} : @m2: Maybe<Bk.Term> -> Bool}(m), None{}, Some{v}, e))

def units.le(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, e: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}) -> Ki.Le(Pl.Term.units(v), Bp.Book.nodes(ds)):
  match ds:
    case Nil{}:
      none.term(Ki.Le(Pl.Term.units(v), 0n), v, e)
    case Con{Bk.Def{+n, +S, +w, +o}, +rest}:
      By.bool(Sd.Name.is_eq(n, k), hit => @e2: {Gh.bod(El.Book.get.if(hit, Bk.Def{n, S, w, o}, El.Book.get(rest, k))) == Some{v} : Maybe<Bk.Term>} -> Ki.Le(Pl.Term.units(v), 1n+Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest))), e2 => (%e2 : Ki.Le(Pl.Term.units(term.or(_, v)), 1n+Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest))); K1.le.succ(Pl.Term.units(w), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), K1.le.trans(Pl.Term.units(w), Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), L1.le.up(Pl.Term.units(S), Pl.Term.units(w)), K1.le.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest))))), e2 => K1.le.succ(Pl.Term.units(v), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), K1.le.trans(Pl.Term.units(v), Bp.Book.nodes(rest), Nat.add(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)), units.le(rest, k, v, e2), L1.le.up(Nat.add(Pl.Term.units(S), Pl.Term.units(w)), Bp.Book.nodes(rest)))))(e)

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
      Side.blocks(Te.get.of(k, ds), s, Bd.Known.of(n, ds))
    case Nt.Home.rt{}:
      Nil{}

def blocks.def(s: Nt.Side, k: List<&2, Word(8n)>, n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Home.blocks(Nt.Home.def{s, k}, n, ds)


# each object of a book is good
def home.good(h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> O.Object.good(Home.blocks(h, n, ds), h, ds):
  match h:
    case Nt.Home.def{+s, +k}:
      {\{Some: +v => e2 => +g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{Cf.core(k, v)}, g2) : O.Object.good(Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, ds); T.side.good(s, n, ds, k, v, e2, g2)); \{None: e2 => g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), None{}, g2) : O.Object.good(Side.blocks(_, s, Bd.Known.of(n, ds)), Nt.Home.def{s, k}, ds); ({==}, Unit{})); \{}}} : @m2: Maybe<Bk.Term> -> @+e2: {Gh.bod(El.Book.get(ds, k)) == m2 : Maybe<Bk.Term>} -> @+g2: {Te.get.of(k, ds) == Cf.core.of(m2, k) : Maybe<&2, Bk.Def>} -> O.Object.good(blocks.def(s, k, n, ds), Nt.Home.def{s, k}, ds)}(Gh.bod(El.Book.get(ds, k)), {==}, Cf.get(ds, k))
    case Nt.Home.rt{}:
      ({==}, Unit{})

# its blocks have the names of their places
def home.named(+h: Nt.Home, +n: Nat, +ds: List<&2, Bk.Def>) -> K1.Yes(Fs.Blocks.are_of(Home.blocks(h, n, ds), h, 0n)):
  K1.p2.fst(K1.Yes(Fs.Blocks.are_of(Home.blocks(h, n, ds), h, 0n)), A.Blocks.land(Home.blocks(h, n, ds), Home.blocks(h, n, ds), ds), home.good(h, n, ds))

# Parts
# -----

# the parts of the homes hs in the program of ds
def Parts.of(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  Bp.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(n, ds))

def in.of2(a: Fl.Atom, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, n: Nat) -> Bool:
  H.Atom.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds))


def has.of(hs: List<&2, Nt.Home>, n: Nat, ds: List<&2, Bk.Def>, s: Nt.Side, k: List<&2, Word(8n)>) -> Bool:
  Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})


def blocks.of(r: List<&2, Nt.Home>, n: Nat, ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Fs.Parts.blocks(Parts.of(r, n, ds))


def in.of(c: Fl.Code, +ds: List<&2, Bk.Def>, hs: List<&2, Nt.Home>, n: Nat) -> Bool:
  H.Code.in(c, Bd.Defs.of(ds), Parts.of(hs, n, ds))


def parts.none(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +h: Nt.Home, +e: K1.No(Bp.Homes.has(hs, h))) -> K1.No(Fs.Parts.has(Parts.of(hs, n, ds), h)):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +t1 = Nt.Home.is_eq(Nt.Home.def{s, k}, h)
      K1.both(K1.No(t1), K1.No(Bp.Homes.has(rest, h)), K1.No(Fs.Parts.has(Parts.of(hs, n, ds), h)), K1.or.false(t1, Bp.Homes.has(rest, h), e), a => b => By.maybe(Bk.Def, Te.get.of(k, ds), m => K1.No(Fs.Parts.has(Bp.Part.con(m, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), h)), parts.none(rest, n, ds, h, b), _ => (%Equal.sym(Bool, t1, False{}, a) : K1.No(Bool.or(_, Fs.Parts.has(Parts.of(rest, n, ds), h))); parts.none(rest, n, ds, h, b))))
    case Con{Nt.Home.rt{}, +rest}:
      parts.none(rest, n, ds, h, K1.p2.snd(K1.No(Nt.Home.is_eq(Nt.Home.rt{}, h)), K1.No(Bp.Homes.has(rest, h)), K1.or.false(Nt.Home.is_eq(Nt.Home.rt{}, h), Bp.Homes.has(rest, h), e)))

# the parts have the names of their homes
def parts.named(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +once: K1.Yes(Bp.Homes.are_once(hs))) -> K1.Yes(Fs.Parts.are_named(Parts.of(hs, n, ds))):
  match hs:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +t4 = Te2.has.def(rest, s, k)
      +t3: Nt.Home = Nt.Home.def{s, k}
      +t1 = parts.named(rest, n, ds, K1.and.r(Bool.not(t4), Bp.Homes.are_once(rest), once))
      By.maybe(Bk.Def, Te.get.of(k, ds), m => @b: K1.Yes(Fs.Blocks.are_of(Side.blocks(m, s, Bd.Known.of(n, ds)), t3, 0n)) -> K1.Yes(Fs.Parts.are_named(Bp.Part.con(m, t3, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds)))), b => t1, +d => b => (-t2 = Fs.Blocks.are_of(Bp.Def.blocks(Bd.Known.of(n, ds), s, d), t3, 0n); (%Equal.sym(Bool, has.of(rest, n, ds, s, k), False{}, parts.none(rest, n, ds, t3, K1.not.t(t4, K1.and.l(Bool.not(t4), Bp.Homes.are_once(rest), once)))) : K1.Yes(Bool.and(Bool.and(Bool.not(_), t2), Fs.Parts.are_named(Parts.of(rest, n, ds)))); K1.and.i(t2, Fs.Parts.are_named(Parts.of(rest, n, ds)), b, t1))))(home.named(t3, n, ds))
    case Con{Nt.Home.rt{}, +rest}:
      parts.named(rest, n, ds, K1.and.r(Bool.not(Bp.Homes.has(rest, Nt.Home.rt{})), Bp.Homes.are_once(rest), once))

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
      {\{None: e2 => g3 => has.same(rest, n, ds, h, cs, g3); \{Some: +d => e2 => \{Tuple: \{True: \{Tuple: a => b => (%a : Same(cs, _, n, ds); %b : Same(_, Nt.Home.def{s, k}, n, ds); %Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{d}, e2) : {Bp.Def.blocks(Bd.Known.of(n, ds), s, d) == Side.blocks(_, s, Bd.Known.of(n, ds)) : List<&2, Fl.Block>}; {==}); \{}}; \{False: g2 => has.same(rest, n, ds, h, cs, g2); \{}}}; \{}}; \{}}} : @m2: Maybe<&2, Bk.Def> -> @e2: {Te.get.of(k, ds) == m2 : Maybe<&2, Bk.Def>} -> @g3: P.Has(Bp.Part.con(m2, Nt.Home.def{s, k}, s, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), h, cs) -> Same(cs, h, n, ds)}(Te.get.of(k, ds), {==}, g)
    case Con{Nt.Home.rt{}, +rest}:
      has.same(rest, n, ds, h, cs, g)

# The start and the runtime
# -------------------------

# all blocks of a program that starts with st
def All.blocks(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Fs.Prog.blocks(Fs.Prog{st, Parts.of(hs, n, ds)})

# a def has no block in the runtime and none in the start
def all.find(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, start: K1.Yes(Te3.are_of.rt(st)), has: K1.Yes(has.of(hs, n, ds, s, k)),
  named: K1.Yes(Fs.Parts.are_named(Parts.of(hs, n, ds)))) -> {Fl.Block.find(All.blocks(st, hs, n, ds), Nt.Fn.def{s, k, u}) == Fl.Block.find(blocks.def(s, k, n, ds), Nt.Fn.def{s, k, u}) : Maybe<&2, Fl.Block>}:
  +t1: Nt.Home = Nt.Home.def{s, k}
  -t2 = Fl.Block.find(blocks.of(hs, n, ds), Nt.Home.fn(t1, u))
  +ps = blocks.of(hs, n, ds)
  +f = {Nt.Fn.def{s, k, u} : Nt.Fn}
  +rest = Te.append.of2(st, ps)
  %Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), Fl.Block.find(ps, f), Fl.Block.find(blocks.def(s, k, n, ds), f), P.find.skip(st, ps, f, P.find.other(st, Nt.Home.rt{}, Fs.Prog.start(), t1, u, {==}, start)), {\{Tuple: cs => \{Tuple: g => e => (%has.same(hs, n, ds, t1, cs, g) : {t2 == Fl.Block.find(_, Nt.Home.fn(t1, u)) : Maybe<&2, Fl.Block>}; e); \{}}; \{}} : @a2: P.At(Parts.of(hs, n, ds), t1, u) -> {t2 == Fl.Block.find(blocks.def(s, k, n, ds), Nt.Home.fn(t1, u)) : Maybe<&2, Fl.Block>}}(P.parts.find(Parts.of(hs, n, ds), t1, u, has, named))) : {Fl.Block.find(All.blocks(st, hs, n, ds), f) == _ : Maybe<&2, Fl.Block>}
  {==}

# Jumps
# -----

# what the leaves need: the start has its names, the parts have theirs. st: the blocks that
# start the program
def Named(-st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>) -> Data:
  K1.P2(K1.Yes(Te3.are_of.rt(st)), K1.Yes(Fs.Parts.are_named(Parts.of(hs, n, ds))))

# the program p takes a jump to f with n values
def All.takes(-st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, -f: Nt.Fn, -m: Nat) -> Data:
  O.Takes(All.blocks(st, hs, n, ds), f, m)

# the home of f has a def in the book, and the program is closed: so it has a part

def def.takes(+st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +m: Nat, g: Named(st, hs, n, ds), has: K1.Yes(has.of(hs, n, ds, s, k)),
  h: O.Takes(blocks.def(s, k, n, ds), Nt.Fn.def{s, k, u}, m)) -> All.takes(st, hs, n, ds, Nt.Fn.def{s, k, u}, m):
  (a, b) = g
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(All.blocks(st, hs, n, ds), Nt.Fn.def{s, k, u}), Fl.Block.find(blocks.def(s, k, n, ds), Nt.Fn.def{s, k, u}), all.find(st, hs, n, ds, s, k, u, a, has, b)) : K1.Yes(Fs.Block.takes(_, m))
  h

# a block of the object cs has a name of its home
def own.name(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +f: Nt.Fn, -m: Nat, +a: K1.Yes(Fs.Blocks.are_of(cs, h, i)), t: O.Takes(cs, f, m)) -> Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>:
  match cs:
    case Nil{}:
      K1.ff(Sigma<&2, &2, Nat, u => {Nt.Home.fn(h, u) == f : Nt.Fn}>, t)
    case Con{+b, +rest}:
      By.bool.of(Fl.Block.is_at(b, f), hit => @t2: K1.Yes(Fs.Block.takes(Fl.Block.find.if(hit, b, z => Fl.Block.find(rest, f)), m)) -> Sigma<&2, &2, Nat, u2 => {Nt.Home.fn(h, u2) == f : Nt.Fn}>, e => t2 => (i, L.same.name(b, Nt.Home.fn(h, i), f, K1.and.l(Te.is_at.fn(b, h, i), Fs.Blocks.are_of(rest, h, 1n+i), a), e)), e => t2 => own.name(rest, h, 1n+i, f, m, K1.and.r(Te.is_at.fn(b, h, i), Fs.Blocks.are_of(rest, h, 1n+i), a), t2))(t)

# the calls of the def k
def call.jump(q: Maybe<Bk.Term>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), +e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, +b: {Te.get.of(k, ds) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  c: A.Calls(ds, k, m), w: K1.Yes(H.Fn.in(Nt.Fn.call(k), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, Nt.Fn.call(k), m):
  match q:
    case None{}:
      K1.ff(All.takes(st, hs, n, ds, Nt.Fn.call(k), m), (%b : K1.Yes(Pl.Info.takes(D.Info.made(_, ds), m)); c))
    case Some{+v}:
      +t5 = T.infos.at(ds, k, v)
      +t3 = Pl.Def.args(Cf.core(k, v))
      +t2 = Cf.code(ds, k, v)
      +t1 = T.Info.at(ds, k, v)
      -t6 = Imp.Info.ds(t1)
      -t4 = Bp.Opt.blocks(Imp.Call.opt(n, T.Infos.at(ds, k, v), t1, t2))
      def.takes(st, hs, n, ds, Nt.Side.call{}, k, 0n, m, g, K1.or_no(Maybe.is_some(&2, Bk.Def, Te.get.of(k, ds)), Fs.Parts.has(Parts.of(hs, n, ds), Te6.def.call(k)), w, (%b : {Maybe.is_some(&2, Bk.Def, Te.get.of(k, ds)) == Maybe.is_some(&2, Bk.Def, _) : Bool}; {==})),
        (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{Cf.core(k, v)}, b) : O.Takes(Side.blocks(_, Nt.Side.call{}, Bd.Known.of(n, ds)), Nt.Fn.call(k), m);
          (%K1.eq.nat(List.length(&2, Bool, t3), m, (%b : K1.Yes(Pl.Info.takes(D.Info.made(_, ds), m)); c)) : O.Takes(Bp.Def.blocks(Bd.Known.of(n, ds), Nt.Side.call{}, Cf.core(k, v)), Nt.Fn.call(k), _); (%T.args.same(ds, k, v, b) : O.Takes(t4, Nt.Fn.call(k), List.length(&2, Bool, _)); %Equal.sym(List<&2, Word(8n)>, k, Cd.Def.name(t2), Pro.name.ok(ds, k, v)) : O.Takes(t4, Nt.Fn.call(_), List.length(&2, Bool, t6)); O.call.entry(n, t1, t2, T.Infos.at(ds, k, v), (%Pro.name.ok(ds, k, v) : O.Takes(Fa.Def.call(t5, t6, t2), Nt.Fn.call(_), List.length(&2, Bool, t6)); (%Equal.sym(List<&2, Bool>, t6, t3, T.args.same(ds, k, v, b)) : O.Takes(Fa.Def.call(t5, _, t2), Nt.Fn.call(k), List.length(&2, Bool, _)); (%Equal.sym(Cd.Def, t2, Who.Def.with(Who2.Book.found(ds), Cf.code.of(ds, k, v)), T.code.with(Who2.Book.found(ds), Nv.Sigs.of(ds), Cf.core(k, v))) : O.Takes(Fa.Def.call(t5, t3, _), Nt.Fn.call(k), List.length(&2, Bool, t3)); T.flat.call.with(Who2.Book.found(ds), Nv.Term.is_fun(v), Nv.Term.arity(v), v, Nv.Sigs.of(ds), t5, k)))))))))

# the block that joins two lists
def join.jump(-st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, +m: Nat, o: R.True(Nat.is_eq(m, 3n))) -> All.takes(st, hs, n, ds, Nt.Fn.rt{67n}, m):
  %Equal.sym(Nat, m, 3n, Nu.eq.nat(m, 3n, o)) : All.takes(st, hs, n, ds, Nt.Fn.rt{67n}, _)
  {==}

def join.both(+f: Nt.Fn, -st: List<&2, Fl.Block>, -hs: List<&2, Nt.Home>, -n: Nat, -ds: List<&2, Bk.Def>, +m: Nat, p: R.P2({f == Nt.Fn.rt{67n} : Nt.Fn}, R.True(Nat.is_eq(m, 3n)))) -> All.takes(st, hs, n, ds, f, m):
  (e, o) = p
  %Equal.sym(Nt.Fn, f, Nt.Fn.rt{67n}, e) : All.takes(st, hs, n, ds, _, m)
  join.jump(st, hs, n, ds, m, o)

# the home of f has a def in the book, and the program is closed: so it has a part
def known.has(b: Bool, -c: Bool, e: {b == True{} : Bool}, h: R.True(Bool.or(Bool.not(b), c))) -> R.True(c):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(R.True(c), e)

# the code of the function k
def tree.jump(q: Maybe<Bk.Term>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), +e: {Gh.bod(El.Book.get(ds, k)) == q : Maybe<Bk.Term>}, +b: {Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)) == Cf.core.of(q, k) : Maybe<&2, Bk.Def>},
  o: R.True(Nat.is_eq(m, 1n)), c: A.Is_fun(ds, k), w: R.True(H.Fn.in(Nt.Fn.tree(k), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, Nt.Fn.tree(k), m):
  match q:
    case None{}:
      K.ff(All.takes(st, hs, n, ds, Nt.Fn.tree(k), m), (%Equal.trans(Maybe<&2, Nv.Sig>, Nm.Trie.get(Nv.Sig, k, Nv.Sigs.of(ds)), Sg.sgm(Gh.bod(El.Book.get(ds, k))), q, Sg.sig.get(ds, k), Equal.cong(Maybe<Bk.Term>, Maybe<&2, Nv.Sig>, z => Sg.sgm(z), Gh.bod(El.Book.get(ds, k)), q, e)) :
        R.True(Pl.Sig.is_fun(_)); c))
    case Some{+v}:
      def.takes(st, hs, n, ds, Nt.Side.tree{}, k, 0n, m, g, known.has(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds))), Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{Nt.Side.tree{}, k}), Equal.cong(Maybe<&2, Bk.Def>, Bool, z => Maybe.is_some(&2, Bk.Def, z), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b), w),
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Some{Cf.core(k, v)}, b) : O.Takes(Side.blocks(_, Nt.Side.tree{}, Bd.Known.of(n, ds)), Nt.Fn.tree(k), m);
          (%Equal.sym(Nat, m, 1n, Nu.eq.nat(m, 1n, o)) : O.Takes(Bp.Def.blocks(Bd.Known.of(n, ds), Nt.Side.tree{}, Cf.core(k, v)), Nt.Fn.tree(k), _); T.tree.takes(n, ds, k, v, e, c))))

def tree.at(+f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), +e: {f == Nt.Fn.tree(j) : Nt.Fn}, o: R.True(Nat.is_eq(m, 1n)), c: A.Is_fun(ds, j), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  All.takes(st, hs, n, ds, f, m):
  %Equal.sym(Nt.Fn, f, Nt.Fn.tree(j), e) : All.takes(st, hs, n, ds, _, m)
  tree.jump(Gh.bod(El.Book.get(ds, j)), st, hs, n, ds, j, m, g, {==}, Cf.get(ds, j), o, c, (%e : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(hs, n, ds))); w))

def tree.both(+f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(st, hs, n, ds), p: Sigma<&2, &2, List<&2, Word(8n)>, j => R.P3({f == Nt.Fn.tree(j) : Nt.Fn}, R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j))>, w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  All.takes(st, hs, n, ds, f, m):
  (+j, q) = p
  (e, r) = q
  (o, c) = r
  tree.at(f, st, hs, n, ds, j, m, g, e, o, c, w)

def last.jump(+f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(st, hs, n, ds),
  p: N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P3({f == Nt.Fn.tree(j) : Nt.Fn}, R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j))>, R.P2({f == Nt.Fn.rt{67n} : Nt.Fn}, R.True(Nat.is_eq(m, 3n)))), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, f, m):
  match p:
    case (True{}, q):
      tree.both(f, st, hs, n, ds, m, g, q, w)
    case (False{}, q):
      join.both(f, st, hs, n, ds, m, q)

def call.at(+f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +m: Nat, g: Named(st, hs, n, ds), +e: {f == Nt.Fn.call(j) : Nt.Fn}, c: A.Calls(ds, j, m), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  All.takes(st, hs, n, ds, f, m):
  %Equal.sym(Nt.Fn, f, Nt.Fn.call(j), e) : All.takes(st, hs, n, ds, _, m)
  call.jump(Gh.bod(El.Book.get(ds, j)), st, hs, n, ds, j, m, g, {==}, Cf.get(ds, j), c, (%e : R.True(H.Fn.in(_, Bd.Defs.of(ds), Parts.of(hs, n, ds))); w))

def call.both(+f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(st, hs, n, ds), p: Sigma<&2, &2, List<&2, Word(8n)>, j => R.P2({f == Nt.Fn.call(j) : Nt.Fn}, A.Calls(ds, j, m))>, w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  All.takes(st, hs, n, ds, f, m):
  (+j, q) = p
  (e, c) = q
  call.at(f, st, hs, n, ds, j, m, g, e, c, w)

def other.jump(+f: Nt.Fn, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +m: Nat, g: Named(st, hs, n, ds),
  p: N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P2({f == Nt.Fn.call(j) : Nt.Fn}, A.Calls(ds, j, m))>,
    N.Alt(Sigma<&2, &2, List<&2, Word(8n)>, j => R.P3({f == Nt.Fn.tree(j) : Nt.Fn}, R.True(Nat.is_eq(m, 1n)), A.Is_fun(ds, j))>, R.P2({f == Nt.Fn.rt{67n} : Nt.Fn}, R.True(Nat.is_eq(m, 3n))))), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, f, m):
  match p:
    case (True{}, q):
      call.both(f, st, hs, n, ds, m, g, q, w)
    case (False{}, q):
      last.jump(f, st, hs, n, ds, m, g, q, w)

# Codes
# -----

# a jump of the object for the side s of the def k
def own.jump(-f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), u: Sigma<&2, &2, Nat, u => {Nt.Home.fn(Nt.Home.def{s, k}, u) == f : Nt.Fn}>, t: O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), f, m)) -> All.takes(st, hs, n, ds, f, m):
  (+i, +e) = u
  %e : All.takes(st, hs, n, ds, _, m)
  def.takes(st, hs, n, ds, s, k, i, m, g, has, (%Equal.sym(Nt.Fn, Nt.Home.fn(Nt.Home.def{s, k}, i), f, e) : O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), _, m); t))

def own.both(+f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), +t: O.Takes(Home.blocks(Nt.Home.def{s, k}, n, ds), f, m)) -> All.takes(st, hs, n, ds, f, m):
  own.jump(f, m, st, hs, n, ds, s, k, g, has, names, own.name(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n, f, m, names, t), t)

def jump.ok(+f: Nt.Fn, +m: Nat, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: R.True(Fs.Parts.has(Parts.of(hs, n, ds), Nt.Home.def{s, k})), +names: R.True(Fs.Blocks.are_of(Home.blocks(Nt.Home.def{s, k}, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Lands(f, m, Home.blocks(Nt.Home.def{s, k}, n, ds), ds), w: R.True(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> All.takes(st, hs, n, ds, f, m):
  match h:
    case (True{}, t):
      own.both(f, m, st, hs, n, ds, s, k, g, has, names, t)
    case (False{}, q):
      other.jump(f, st, hs, n, ds, m, g, q, w)

# Fs.Code.jumps takes the three parts from the left
def arm.ok(+a: Bool, +b: Bool, +c: Bool, +i: Bool, +j: Bool, -k: Bool, +w: K1.Yes(Bool.and(a, Bool.and(b, c))), f: K1.Yes(a) -> K1.Yes(i), g: K1.Yes(b) -> K1.Yes(j), h: K1.Yes(c) -> K1.Yes(k)) -> K1.Yes(Bool.and(Bool.and(i, j), k)):
  K1.and.i(Bool.and(i, j), k, K1.and.i(i, j, f(K1.and.l(a, Bool.and(b, c), w)), g(K1.and.l(b, c, K1.and.r(a, Bool.and(b, c), w)))), h(K1.and.r(b, c, K1.and.r(a, Bool.and(b, c), w))))

# the jumps of a code find their blocks
def code.ok(c: Fl.Code, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: K1.Yes(has.of(hs, n, ds, s, k)), +names: K1.Yes(Fs.Blocks.are_of(blocks.def(s, k, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Code.land(c, blocks.def(s, k, n, ds), ds), +w: K1.Yes(in.of(c, ds, hs, n))) -> K1.Yes(Fs.Code.jumps(c, All.blocks(st, hs, n, ds))):
  match c:
    case Fl.Code.op{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(H.Op.in(a, Bd.Defs.of(ds), Parts.of(hs, n, ds)), in.of(d, ds, hs, n), w))
    case Fl.Code.push{+f, +as, +d}:
      +t1 = H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(hs, n, ds))
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(t1, in.of(d, ds, hs, n), K1.and.r(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)), Bool.and(t1, in.of(d, ds, hs, n)), w)))
    case Fl.Code.open{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.split{_, +a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.unpair{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.pair{_, +a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.data{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.rfl{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.norm{+a, +d}:
      code.ok(d, st, hs, n, ds, s, k, g, has, names, h, K1.and.r(in.of2(a, ds, hs, n), in.of(d, ds, hs, n), w))
    case Fl.Code.mat{+a, _, +x, +y}:
      (i, j) = h
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of(x, ds, hs, n), in.of(y, ds, hs, n)), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.more{+a, +x, +y}:
      (i, j) = h
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of(x, ds, hs, n), in.of(y, ds, hs, n)), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.num{_, +a, +x, +y}:
      (i, j) = h
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of(x, ds, hs, n), in.of(y, ds, hs, n)), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.test{_, _, _, +x, +y}:
      (i, j) = h
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), w, z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.len{+a, +x, +y}:
      (i, j) = h
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of(x, ds, hs, n), in.of(y, ds, hs, n)), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.at{+a, _, _, +x, +y}:
      (i, j) = h
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of(x, ds, hs, n), in.of(y, ds, hs, n)), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.put{+a, _, _, +v, +x, +y}:
      (i, j) = h
      -t2 = Bool.and(in.of(x, ds, hs, n), in.of(y, ds, hs, n))
      K1.both_in(in.of(x, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, All.blocks(st, hs, n, ds)), Fs.Code.jumps(y, All.blocks(st, hs, n, ds)), K1.and.r(in.of2(v, ds, hs, n), t2, K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of2(v, ds, hs, n), t2), w)), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.arm{+a, _, _, +x, +l, +y}:
      (i, (o, j)) = h
      +t3 = All.blocks(st, hs, n, ds)
      arm.ok(in.of(x, ds, hs, n), in.of(l, ds, hs, n), in.of(y, ds, hs, n), Fs.Code.jumps(x, t3), Fs.Code.jumps(l, t3), Fs.Code.jumps(y, t3), K1.and.r(in.of2(a, ds, hs, n), Bool.and(in.of(x, ds, hs, n), Bool.and(in.of(l, ds, hs, n), in.of(y, ds, hs, n))), w), z => code.ok(x, st, hs, n, ds, s, k, g, has, names, i, z), z => code.ok(l, st, hs, n, ds, s, k, g, has, names, o, z), z => code.ok(y, st, hs, n, ds, s, k, g, has, names, j, z))
    case Fl.Code.jump{+f, +as}:
      jump.ok(f, List.length(&2, Fl.Atom, as), st, hs, n, ds, s, k, g, has, names, h, K1.and.l(H.Fn.in(f, Bd.Defs.of(ds), Parts.of(hs, n, ds)), H.Atoms.in(as, Bd.Defs.of(ds), Parts.of(hs, n, ds)), w))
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
def jumps.ok(bs: List<&2, Fl.Block>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +g: Named(st, hs, n, ds), +has: K1.Yes(has.of(hs, n, ds, s, k)),
  +names: K1.Yes(Fs.Blocks.are_of(blocks.def(s, k, n, ds), Nt.Home.def{s, k}, 0n)), h: A.Blocks.land(bs, blocks.def(s, k, n, ds), ds), +w: K1.Yes(H.Blocks.in(bs, Bd.Defs.of(ds), Parts.of(hs, n, ds)))) -> K1.Yes(All.jumps(bs, All.blocks(st, hs, n, ds))):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (a, b) = h
      -t1 = H.Blocks.in(rest, Bd.Defs.of(ds), Parts.of(hs, n, ds))
      K1.and.i(Fs.Code.jumps(c, All.blocks(st, hs, n, ds)), All.jumps(rest, All.blocks(st, hs, n, ds)), code.ok(c, st, hs, n, ds, s, k, g, has, names, a, K1.and.l(in.of(c, ds, hs, n), t1, w)), jumps.ok(rest, st, hs, n, ds, s, k, g, has, names, b, K1.and.r(in.of(c, ds, hs, n), t1, w)))

# and Select can write them. The block b stays whole: its size is compared with a large number
def blocks.ok(bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +j: K1.Yes(All.jumps(bs, all)), +f: O.Object.fit(bs)) -> K1.Yes(Fs.Blocks.are_ok(bs, all)):
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +t2 = Te3.fits.most(b)
      +t1 = Fs.Block.jumps(b, all)
      K1.and.i(Bool.and(t2, t1), Fs.Blocks.are_ok(rest, all), K1.and.i(t2, t1, K1.and.l(t2, Pl.Blocks.fit(rest, Fs.Room.most()), f), K1.and.l(t1, All.jumps(rest, all), j)), blocks.ok(rest, all, K1.and.r(t1, All.jumps(rest, all), j), K1.and.r(t2, Pl.Blocks.fit(rest, Fs.Room.most()), f)))

def append.ok(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +all: List<&2, Fl.Block>, +a: K1.Yes(Fs.Blocks.are_ok(as, all)), +b: K1.Yes(Fs.Blocks.are_ok(bs, all))) -> K1.Yes(Fs.Blocks.are_ok(Te.append.of2(as, bs), all)):
  match as:
    case Nil{}:
      b
    case Con{+x, +rest}:
      K1.and.i(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(Te.append.of2(rest, bs), all), K1.and.l(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(rest, all), a), append.ok(rest, bs, all, K1.and.r(Fs.Block.is_ok(x, all), Fs.Blocks.are_ok(rest, all), a), b))

# the homes that two lists of blocks name
def in.split(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, +h: K1.Yes(H.Blocks.in(Te.append.of2(as, bs), bk, ps))) -> K1.P2(K1.Yes(H.Blocks.in(as, bk, ps)), K1.Yes(H.Blocks.in(bs, bk, ps))):
  match as:
    case Nil{}:
      ({==}, h)
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      -t3 = H.Blocks.in(Te.append.of2(rest, bs), bk, ps)
      -t2 = H.Blocks.in(rest, bk, ps)
      +t1 = H.Code.in(c, bk, ps)
      K1.both(K1.Yes(t2), K1.Yes(H.Blocks.in(bs, bk, ps)), K1.P2(K1.Yes(Bool.and(t1, t2)), K1.Yes(H.Blocks.in(bs, bk, ps))), in.split(rest, bs, bk, ps, K1.and.r(t1, t3, h)), x => y => (K1.and.i(t1, t2, K1.and.l(t1, t3, h), x), y))

# Homes that are there
# --------------------

# a home of hs that has a def in the book has a part
def has.part(hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, -d: Bk.Def, +e: {Te.get.of(k, ds) == Some{d} : Maybe<&2, Bk.Def>}, h: K1.Yes(Te2.has.def(hs, s, k))) ->
  K1.Yes(has.of(hs, n, ds, s, k)):
  match hs:
    case Nil{}:
      h
    case Con{Nt.Home.rt{}, +rest}:
      has.part(rest, n, ds, s, k, d, e, h)
    case Con{Nt.Home.def{+t, +j}, +rest}:
      +t3 = Te5.is_eq.def(t, j, s, k)
      +t2: Nt.Home = Nt.Home.def{s, k}
      +t1: Nt.Home = Nt.Home.def{t, j}
      By.bool.of(t3, b => @h2: K1.Yes(Bool.or(b, Te2.has.def(rest, s, k))) -> K1.Yes(Fs.Parts.has(Parts.of(Con{t1, rest}, n, ds), t2)), +a => h2 => (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(j, ds), Some{d}, (%Equal.sym(List<&2, Word(8n)>, j, k, Equal.cong(Nt.Home, List<&2, Word(8n)>, h3 => {\{Nt.Home.def: _ => k2 => k2; \{Nt.Home.rt: Nil{}; \{}}} : @h22: Nt.Home -> List<&2, Word(8n)>}(h3), t1, t2, P.home.eq(t1, t2, a))) : {Nm.Trie.get(Bk.Def, _, Bd.Defs.of(ds)) == Some{d} : Maybe<&2, Bk.Def>}; e)) : K1.Yes(Fs.Parts.has(Bp.Part.con(_, t1, t, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), t2)); %Equal.sym(Bool, t3, True{}, a) : K1.Yes(Bool.or(_, has.of(rest, n, ds, s, k))); {==}), a => +h2 => By.maybe(Bk.Def, Te.get.of(j, ds), m => K1.Yes(Fs.Parts.has(Bp.Part.con(m, t1, t, Bd.Known.of(n, ds), Parts.of(rest, n, ds)), t2)), has.part(rest, n, ds, s, k, d, e, h2), _ => Bo.or.r(t3, has.of(rest, n, ds, s, k), has.part(rest, n, ds, s, k, d, e, h2))))(h)

# All parts
# ---------

# each home of js is one of hs
def Homes.sub(js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{h, rest}:
      Bool.and(Bp.Homes.has(hs, h), Homes.sub(rest, hs))

def sub.more(js: List<&2, Nt.Home>, +hs: List<&2, Nt.Home>, +g: Nt.Home, +a: K1.Yes(Homes.sub(js, hs))) -> K1.Yes(Homes.sub(js, Con{g, hs})):
  match js:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      +t1 = Bp.Homes.has(hs, h)
      K1.and.i(Bool.or(Nt.Home.is_eq(g, h), t1), Homes.sub(rest, Con{g, hs}), Bo.or.r(Nt.Home.is_eq(g, h), t1, K1.and.l(t1, Homes.sub(rest, hs), a)), sub.more(rest, hs, g, K1.and.r(t1, Homes.sub(rest, hs), a)))

def sub.refl(hs: List<&2, Nt.Home>) -> K1.Yes(Homes.sub(hs, hs)):
  match hs:
    case Nil{}:
      {==}
    case Con{+h, +rest}:
      K1.and.i(Bool.or(Nt.Home.is_eq(h, h), Bp.Homes.has(rest, h)), Homes.sub(rest, hs), By.bool(Nt.Home.is_eq(h, h), a => @h2: K1.Yes(a) -> K1.Yes(Bool.or(a, Bp.Homes.has(rest, h))), h2 => {==}, h2 => K1.ff(K1.Yes(Bp.Homes.has(rest, h)), h2))({\{Nt.Home.def: +s => +k => K1.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), True{}, K1.and.l(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(0n, 0n), O.fn.refl(Nt.Fn.def{s, k, 0n})), {==}); \{Nt.Home.rt: {==}; \{}}} : @h3: Nt.Home -> K1.Yes(Nt.Home.is_eq(h3, h3))}(h)), sub.more(rest, rest, h, sub.refl(rest)))

# the parts of the homes js, which are some of the homes hs of the program
def parts.ok(js: List<&2, Nt.Home>, +st: List<&2, Fl.Block>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: K1.Yes(Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432))), +g: Named(st, hs, n, ds), +h: K1.Yes(Homes.sub(js, hs)), w: K1.Yes(H.Blocks.in(blocks.of(js, n, ds), Bd.Defs.of(ds), Parts.of(hs, n, ds)))) ->
  K1.Yes(Fs.Blocks.are_ok(blocks.of(js, n, ds), All.blocks(st, hs, n, ds))):
  match js:
    case Nil{}:
      {==}
    case Con{Nt.Home.rt{}, +rest}:
      parts.ok(rest, st, hs, n, ds, small, g, K1.and.r(Bp.Homes.has(hs, Nt.Home.rt{}), Homes.sub(rest, hs), h), w)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      +t10 = Bd.Defs.of(ds)
      +t9: Nt.Home = Nt.Home.def{s, k}
      +t8 = K1.and.r(Te2.has.def(hs, s, k), Homes.sub(rest, hs), h)
      +t7 = blocks.of(rest, n, ds)
      +t5 = Parts.of(hs, n, ds)
      +t3 = blocks.def(s, k, n, ds)
      +t2 = All.blocks(st, hs, n, ds)
      +t1 = Bd.Known.of(n, ds)
      By.maybe.of(Bk.Def, Te.get.of(k, ds), m => (-t4 = Fs.Parts.blocks(Bp.Part.con(m, t9, s, t1, Parts.of(rest, n, ds))); @+w2: K1.Yes(H.Blocks.in(t4, t10, t5)) -> K1.Yes(Fs.Blocks.are_ok(t4, t2))), +e => +w2 => parts.ok(rest, st, hs, n, ds, small, g, t8, w2), +d => +e => w2 => (+t6 = Bp.Def.blocks(t1, s, d); K1.both(K1.Yes(H.Blocks.in(t6, t10, t5)), K1.Yes(H.Blocks.in(t7, t10, t5)), K1.Yes(Fs.Blocks.are_ok(List.append(&2, Fl.Block, t6, t7), t2)), in.split(t6, t7, t10, t5, w2), x => y => append.ok(t6, t7, t2, (%e : K1.Yes(Fs.Blocks.are_ok(Side.blocks(_, s, t1), t2)); blocks.ok(t3, t2, jumps.ok(t3, st, hs, n, ds, s, k, g, has.part(hs, n, ds, s, k, d, e, K1.and.l(Te2.has.def(hs, s, k), Homes.sub(rest, hs), h)), home.named(t9, n, ds), K1.p2.snd(K1.Yes(Fs.Blocks.are_of(t3, t9, 0n)), A.Blocks.land(t3, t3, ds), home.good(t9, n, ds)), (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k, ds), Some{d}, e) : K1.Yes(H.Blocks.in(Side.blocks(_, s, t1), t10, t5)); x)), {\{Nt.Home.def: +s2 => +k2 => {\{Some: +v => e2 => +g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k2, ds), Some{Cf.core(k2, v)}, g2) : O.Object.fit(Side.blocks(_, s2, t1)); T.side.fit(s2, n, ds, k2, v, g2, lt.of(Pl.Term.units(Pl.Def.term(Cf.core(k2, v))), Bp.Book.nodes(ds), U32.to_nat(33554432), units.le(ds, k2, v, e2), (%small : {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == _ : Bool}; {==})))); \{None: e2 => g2 => (%Equal.sym(Maybe<&2, Bk.Def>, Te.get.of(k2, ds), None{}, g2) : O.Object.fit(Side.blocks(_, s2, t1)); {==}); \{}}} : @m2: Maybe<Bk.Term> -> @e2: {Gh.bod(El.Book.get(ds, k2)) == m2 : Maybe<Bk.Term>} -> @+g2: {Te.get.of(k2, ds) == Cf.core.of(m2, k2) : Maybe<&2, Bk.Def>} -> O.Object.fit(blocks.def(s2, k2, n, ds))}(Gh.bod(El.Book.get(ds, k2)), {==}, Cf.get(ds, k2)); \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> O.Object.fit(Home.blocks(h2, n, ds))}(t9))), parts.ok(rest, st, hs, n, ds, small, g, t8, y)))))(w)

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

def start.names(g: Maybe<&2, Nv.Sig>, -ns: Nm.Trie<Fc.Info>) -> K1.Yes(Fs.Blocks.are_of(Start.of(g, ns), Nt.Home.rt{}, Fs.Prog.start())):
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

def prog.of(+g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>, +small: K1.Yes(Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432))), +a: Named(Start.of(g, ns), hs, n, ds), e: {Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds)) == g : Maybe<&2, Nv.Sig>},
  w: K1.P2(K1.Yes(H.Blocks.in(Start.of(g, ns), Bd.Defs.of(ds), Parts.of(hs, n, ds))), K1.Yes(H.Blocks.in(blocks.of(hs, n, ds), Bd.Defs.of(ds), Parts.of(hs, n, ds))))) -> K1.Yes(Fs.Prog.is_ok.of(Start.of(g, ns), Parts.of(hs, n, ds), All.blocks(Start.of(g, ns), hs, n, ds))):
  (x, y) = w
  -t1 = Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds))
  +st = Start.of(g, ns)
  +ps = Parts.of(hs, n, ds)
  +all = All.blocks(st, hs, n, ds)
  +i = Te3.are_of.rt(st)
  +j = Fs.Parts.are_named(ps)
  +k = Fs.Block.takes(Fl.Block.find(all, Nt.Fn.rt{Fs.Prog.start()}), 1n)
  K1.and.i(Bool.and(Bool.and(i, j), k), Fs.Blocks.are_ok(Te3.append.of2(st, ps), all), K1.and.i(Bool.and(i, j), k, K1.and.i(i, j, K1.p2.fst(K1.Yes(i), K1.Yes(j), a), K1.p2.snd(K1.Yes(i), K1.Yes(j), a)), {\{None: {==}; \{Some: \{Nv.Sig.run: {==}; \{Nv.Sig.fun: _ => {==}; \{}}}; \{}}} : @g2: Maybe<&2, Nv.Sig> -> All.takes(Start.of(g2, ns), hs, n, ds, Nt.Fn.rt{Fs.Prog.start()}, 1n)}(g)), append.ok(st, Fs.Parts.blocks(ps), all, blocks.ok(st, all, {\{None: a2 => e2 => w2 => {==}; \{Some: \{Nv.Sig.run: a2 => e2 => w2 => (+f = H.Fn.in(Nt.Fn.call(Main()), Bd.Defs.of(ds), Parts.of(hs, n, ds)); K1.and.i(Fs.Block.takes(Fl.Block.find(All.blocks(Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds), Nt.Fn.call(Main())), 0n), True{}, call.jump(Gh.bod(El.Book.get(ds, Main())), Start.of(Some{Nv.Sig.run{}}, ns), hs, n, ds, Main(), 0n, a2, {==}, Cf.get(ds, Main()), A.run.takes(ds, Main(), (%Equal.sym(Maybe<&2, Nv.Sig>, t1, Some{Nv.Sig.run{}}, e2) : K1.Yes(Pl.Sig.is_run(_)); {==})), K1.and.l(f, True{}, K1.and.l(Bool.and(f, True{}), True{}, w2))), {==})); \{Nv.Sig.fun: _ => a2 => e2 => w2 => {==}; \{}}}; \{}}} : @g3: Maybe<&2, Nv.Sig> -> @a2: Named(Start.of(g3, ns), hs, n, ds) -> @e2: {t1 == g3 : Maybe<&2, Nv.Sig>} -> @w2: K1.Yes(H.Blocks.in(Start.of(g3, ns), Bd.Defs.of(ds), Parts.of(hs, n, ds))) -> K1.Yes(All.jumps(Start.of(g3, ns), All.blocks(Start.of(g3, ns), hs, n, ds)))}(g, a, e, x), start.fit(g, ns)), parts.ok(hs, st, hs, n, ds, small, a, sub.refl(hs), y)))

def law.of(+n: Nat, +ds: List<&2, Bk.Def>, +small: K1.Yes(Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432))), +hs: List<&2, Nt.Home>, +ok: Bp.Homes.are_ok(n, ds, hs)) -> K1.Yes(Fs.Prog.is_ok(Bp.Book.prog(n, ds, hs))):
  +t1 = Start.infos(ds)
  +g = Nm.Trie.get(Nv.Sig, Main(), Nv.Sigs.of(ds))
  +once = Bp.Homes.are_once(hs)
  +closed = Bp.Prog.is_closed(Bp.Book.prog(n, ds, hs), Bd.Defs.of(ds))
  prog.of(g, t1, hs, n, ds, small, (start.names(g, t1), parts.named(hs, n, ds, K1.and.l(once, closed, ok))), {==},
    in.split(Start.of(g, t1), blocks.of(hs, n, ds), Bd.Defs.of(ds), Parts.of(hs, n, ds),
      (%H.blocks.in(List.append(&2, Fl.Block, Start.of(g, t1), blocks.of(hs, n, ds)), Bd.Defs.of(ds), Parts.of(hs, n, ds)) : K1.Yes(_); K1.and.r(once, closed, ok))))

def Bp.prog.is_ok(n, ds, small, hs, ok):
  law.of(n, ds, small, hs, ok)
