# Programs: the block of a name
# =============================
#
# The blocks of a part have the names of its home, and each home is there once. So the
# block that a program has for a name is the one of the part of its home.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./rel.bend as R
import ./name_eq.bend as E
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# Lists of blocks
# ---------------

def Find.or(m: Maybe<&2, Fl.Block>, n: Maybe<&2, Fl.Block>) -> Maybe<&2, Fl.Block>:
  match m:
    case Some{_}:
      m
    case None{}:
      n

def find.append(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn) -> {Fl.Block.find(Te.append.of2(as, bs), f) == Find.or(Fl.Block.find(as, f), Fl.Block.find(bs, f)) : Maybe<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      By.bool(Fl.Block.is_at(b, f), hit => {Fl.Block.find.if(hit, b, u => Fl.Block.find(Te.append.of2(rest, bs), f)) == Find.or(Fl.Block.find.if(hit, b, u => Fl.Block.find(rest, f)), Fl.Block.find(bs, f)) : Maybe<&2, Fl.Block>}, {==}, find.append(rest, bs, f))

# functions of two homes are not the same
def home.other(h: Nt.Home, g: Nt.Home, +u: Nat, +v: Nat, e: K1.No(Nt.Home.is_eq(h, g))) -> K1.No(Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(g, v))):
  match h g:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      {\{True: \{True: h2 => K1.ft(K1.No(Nat.is_eq(u, v)), h2); \{False: h2 => {==}; \{}}}; \{False: _ => h2 => {==}; \{}}} : @a2: Bool -> @b2: Bool -> @h2: K1.No(Bool.and(Bool.and(a2, b2), True{})) -> K1.No(Bool.and(Bool.and(a2, b2), Nat.is_eq(u, v)))}(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), e)
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{} Nt.Home.rt{}:
      K1.ft(K1.No(Nat.is_eq(u, v)), e)

def none.if(hit: Bool, -b: Fl.Block, -r: Maybe<&2, Fl.Block>, h: K1.No(hit), g: {r == None{} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find.if(hit, b, u => r) == None{} : Maybe<&2, Fl.Block>}:
  match hit:
    case True{}:
      K1.ft({Some{b} == None{} : Maybe<&2, Fl.Block>}, h)
    case False{}:
      g

# the block b has the name g
def at.name(b: Fl.Block, +g: Nt.Fn, -f: Nt.Fn, h: K1.Yes(Fl.Block.is_at(b, g))) -> {Fl.Block.is_at(b, f) == Nt.Fn.is_eq(g, f) : Bool}:
  match b:
    case Fl.Block{+j, _, _, _}:
      Equal.cong(Nt.Fn, Bool, i => Nt.Fn.is_eq(i, f), j, g, E.fn.eq(j, g, h))

# the blocks of a home do not have the name of another one
def find.other(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +g: Nt.Home, +v: Nat, +e: K1.No(Nt.Home.is_eq(h, g)), +n: K1.Yes(Fs.Blocks.are_of(cs, h, i))) -> {Te.find.fn(cs, g, v) == None{} : Maybe<&2, Fl.Block>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      none.if(Te.is_at.fn(b, g, v), b, Te.find.fn(rest, g, v),
        (%home.other(h, g, i, v, e) : {Te.is_at.fn(b, g, v) == _ : Bool}; at.name(b, Nt.Home.fn(h, i), Nt.Home.fn(g, v), K1.and.l(Te.is_at.fn(b, h, i), Fs.Blocks.are_of(rest, h, 1n+i), n))),
        find.other(rest, h, 1n+i, g, v, e, K1.and.r(Te.is_at.fn(b, h, i), Fs.Blocks.are_of(rest, h, 1n+i), n)))

# Parts
# -----

def Fn.home(f: Nt.Fn) -> Nt.Home:
  match f:
    case Nt.Fn.def{s, k, _}:
      Nt.Home.def{s, k}
    case Nt.Fn.rt{_}:
      Nt.Home.rt{}

def or.none(m: Maybe<&2, Fl.Block>) -> {Find.or(m, None{}) == m : Maybe<&2, Fl.Block>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the parts ps have the blocks cs for the home h
def Has(ps: List<&2, Fs.Part>, -h: Nt.Home, -cs: List<&2, Fl.Block>) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Fs.Part{g, bs}, rest}:
      K1.Alt(K1.P2({g == h : Nt.Home}, {bs == cs : List<&2, Fl.Block>}), Has(rest, h, cs))

def home.eq(h: Nt.Home, g: Nt.Home, +e: K1.Yes(Nt.Home.is_eq(h, g))) -> {h == g : Nt.Home}:
  match h g:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +a = {E.fn.eq(Nt.Fn.def{s, k, 0n}, Nt.Fn.def{t, j, 0n}, e) : {Nt.Fn.def{s, k, 0n} == Nt.Fn.def{t, j, 0n} : Nt.Fn}}
      %a : {Fn.home(Nt.Fn.def{s, k, 0n}) == Fn.home(_) : Nt.Home}
      {==}
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      K1.ff({h == g : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      K1.ff({h == g : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}

# the blocks of the part cs, then the others, which have not the name f
def find.first(+cs: List<&2, Fl.Block>, +rest: List<&2, Fl.Block>, +f: Nt.Fn, h: {Fl.Block.find(rest, f) == None{} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find(Te.append.of2(cs, rest), f) == Fl.Block.find(cs, f) : Maybe<&2, Fl.Block>}:
  +t1 = Fl.Block.find(cs, f)
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Te.append.of2(cs, rest), f), Find.or(t1, Fl.Block.find(rest, f)), t1, find.append(cs, rest, f),
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), None{}, h) : {Find.or(t1, _) == t1 : Maybe<&2, Fl.Block>}; or.none(t1)))

# the blocks cs have not the name f, but the others can have it
def find.skip(+cs: List<&2, Fl.Block>, +rest: List<&2, Fl.Block>, +f: Nt.Fn, h: {Fl.Block.find(cs, f) == None{} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find(Te.append.of2(cs, rest), f) == Fl.Block.find(rest, f) : Maybe<&2, Fl.Block>}:
  -t1 = Fl.Block.find(rest, f)
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Te.append.of2(cs, rest), f), Find.or(Fl.Block.find(cs, f), t1), t1, find.append(cs, rest, f),
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, f), None{}, h) : {Find.or(_, t1) == t1 : Maybe<&2, Fl.Block>}; {==}))

# what R.Parts.are_named says of the first part
def named.parts(+g: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +h: K1.Yes(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest}))) ->
  K1.P3(K1.No(Fs.Parts.has(rest, g)), K1.Yes(Fs.Blocks.are_of(bs, g, 0n)), K1.Yes(Fs.Parts.are_named(rest))):
  +a = Te2.not.rt(g)
  +b = Te2.not.of2(rest, g)
  +c = Fs.Blocks.are_of(bs, g, 0n)
  +d = Fs.Parts.are_named(rest)
  +abc = {K1.and.l(Bool.and(Bool.and(a, b), c), d, h) : K1.Yes(Bool.and(Bool.and(a, b), c))}
  (K1.not.t(Fs.Parts.has(rest, g), K1.and.r(a, b, K1.and.l(Bool.and(a, b), c, abc))), (K1.and.r(Bool.and(a, b), c, abc), K1.and.r(Bool.and(Bool.and(a, b), c), d, h)))

# a home that is not there has no blocks
def parts.none(ps: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +e: K1.No(Fs.Parts.has(ps, h)), +n: K1.Yes(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      +t3 = Nt.Home.is_eq(g, h)
      -t2 = Fl.Block.find(Te2.append.of2(bs, rest), Nt.Home.fn(h, u))
      -t1 = Fs.Parts.has(rest, h)
      {\{Tuple: _ => \{Tuple: a => b => (%parts.none(rest, h, u, K1.p2.snd(K1.No(t3), K1.No(t1), K1.or.false(t3, t1, e)), b) : {t2 == _ : Maybe<&2, Fl.Block>}; find.skip(bs, Fs.Parts.blocks(rest), Nt.Home.fn(h, u), find.other(bs, g, 0n, h, u, K1.p2.fst(K1.No(t3), K1.No(t1), K1.or.false(t3, t1, e)), a))); \{}}; \{}} : @n2: K1.P3(K1.No(Fs.Parts.has(rest, g)), K1.Yes(Fs.Blocks.are_of(bs, g, 0n)), K1.Yes(Fs.Parts.are_named(rest))) -> {t2 == None{} : Maybe<&2, Fl.Block>}}(named.parts(g, bs, rest, n))

# what a program with the parts ps has for the home h
def At(-ps: List<&2, Fs.Part>, -h: Nt.Home, -u: Nat) -> Data:
  Sigma<&2, &2, List<&2, Fl.Block>, cs => K1.P2(Has(ps, h, cs), {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == Te.find.fn(cs, h, u) : Maybe<&2, Fl.Block>})>

# the program has the blocks of its parts
def parts.find(ps: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +e: K1.Yes(Fs.Parts.has(ps, h)), +n: K1.Yes(Fs.Parts.are_named(ps))) -> At(ps, h, u):
  match ps:
    case Nil{}:
      K1.ff(At(ps, h, u), e)
    case Con{Fs.Part{+g, +bs}, +rest}:
      {\{True: e2 => c2 => \{Tuple: a => \{Tuple: _ => d => (%home.eq(g, h, e2) : At(Con{Fs.Part{g, bs}, rest}, _, u); (bs, ((True{}, ({==}, {==})), find.first(bs, Fs.Parts.blocks(rest), Nt.Home.fn(g, u), parts.none(rest, g, u, a, d))))); \{}}; \{}}; \{False: e2 => c2 => \{Tuple: _ => \{Tuple: o => d => {\{Tuple: cs => \{Tuple: i2 => j2 => (cs, ((False{}, i2), (%j2 : {Fl.Block.find(Te2.append.of2(bs, rest), Nt.Home.fn(h, u)) == _ : Maybe<&2, Fl.Block>}; find.skip(bs, Fs.Parts.blocks(rest), Nt.Home.fn(h, u), find.other(bs, g, 0n, h, u, e2, o))))); \{}}; \{}} : @r2: At(rest, h, u) -> At(Con{Fs.Part{g, bs}, rest}, h, u)}(parts.find(rest, h, u, c2, d)); \{}}; \{}}; \{}}} : @b2: Bool -> @+e2: {Nt.Home.is_eq(g, h) == b2 : Bool} -> @c2: K1.Yes(Bool.or(b2, Fs.Parts.has(rest, h))) -> @n2: K1.P3(K1.No(Fs.Parts.has(rest, g)), K1.Yes(Fs.Blocks.are_of(bs, g, 0n)), K1.Yes(Fs.Parts.are_named(rest))) -> At(Con{Fs.Part{g, bs}, rest}, h, u)}(Nt.Home.is_eq(g, h), {==}, e, named.parts(g, bs, rest, n))
