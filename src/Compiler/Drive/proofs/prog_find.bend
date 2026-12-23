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
import ./run.bend as N
import ./val_kit.bend as K
import ./name_eq.bend as E
import ./code_kit.bend as Ki

# Lists of blocks
# ---------------

def Find.or(m: Maybe<&2, Fl.Block>, n: Maybe<&2, Fl.Block>) -> Maybe<&2, Fl.Block>:
  match m:
    case Some{b}:
      Some{b}
    case None{}:
      n

def append.if(hit: Bool, -b: Fl.Block, -r: Maybe<&2, Fl.Block>, -s: Maybe<&2, Fl.Block>, -n: Maybe<&2, Fl.Block>, e: {s == Find.or(r, n) : Maybe<&2, Fl.Block>}) -> {Fl.Block.find.if(hit, b, u => s) == Find.or(Fl.Block.find.if(hit, b, u => r), n) : Maybe<&2, Fl.Block>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      e

def find.append(as: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +f: Nt.Fn) -> {Fl.Block.find(List.append(&2, Fl.Block, as, bs), f) == Find.or(Fl.Block.find(as, f), Fl.Block.find(bs, f)) : Maybe<&2, Fl.Block>}:
  match as:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      append.if(Fl.Block.is_at(b, f), b, Fl.Block.find(rest, f), Fl.Block.find(List.append(&2, Fl.Block, rest, bs), f), Fl.Block.find(bs, f), find.append(rest, bs, f))

# Homes
# -----

def and.third(a: Bool, b: Bool, c: Bool, h: {Bool.and(Bool.and(a, b), True{}) == False{} : Bool}) -> {Bool.and(Bool.and(a, b), c) == False{} : Bool}:
  match a b:
    case True{} True{}:
      K.ft({c == False{} : Bool}, h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# functions of two homes are not the same
def home.other(h: Nt.Home, g: Nt.Home, +u: Nat, +v: Nat, e: {Nt.Home.is_eq(h, g) == False{} : Bool}) -> {Nt.Fn.is_eq(Nt.Home.fn(h, u), Nt.Home.fn(g, v)) == False{} : Bool}:
  match h g:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      and.third(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, j), Nat.is_eq(u, v), e)
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{} Nt.Home.rt{}:
      K.ft({Nat.is_eq(u, v) == False{} : Bool}, e)

def none.if(hit: Bool, -b: Fl.Block, -r: Maybe<&2, Fl.Block>, h: {hit == False{} : Bool}, g: {r == None{} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find.if(hit, b, u => r) == None{} : Maybe<&2, Fl.Block>}:
  match hit:
    case True{}:
      K.ft({Some{b} == None{} : Maybe<&2, Fl.Block>}, h)
    case False{}:
      g

# the block b has the name g
def at.name(b: Fl.Block, +g: Nt.Fn, -f: Nt.Fn, h: R.True(Fl.Block.is_at(b, g))) -> {Fl.Block.is_at(b, f) == Nt.Fn.is_eq(g, f) : Bool}:
  match b:
    case Fl.Block{+j, _, _, _}:
      Equal.cong(Nt.Fn, Bool, i => Nt.Fn.is_eq(i, f), j, g, E.fn.eq(j, g, h))

# the blocks of a home do not have the name of another one
def find.other(cs: List<&2, Fl.Block>, +h: Nt.Home, +i: Nat, +g: Nt.Home, +v: Nat, +e: {Nt.Home.is_eq(h, g) == False{} : Bool}, +n: R.True(Fs.Blocks.are_of(cs, h, i))) -> {Fl.Block.find(cs, Nt.Home.fn(g, v)) == None{} : Maybe<&2, Fl.Block>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      none.if(Fl.Block.is_at(b, Nt.Home.fn(g, v)), b, Fl.Block.find(rest, Nt.Home.fn(g, v)),
        Equal.trans(Bool, Fl.Block.is_at(b, Nt.Home.fn(g, v)), Nt.Fn.is_eq(Nt.Home.fn(h, i), Nt.Home.fn(g, v)), False{}, at.name(b, Nt.Home.fn(h, i), Nt.Home.fn(g, v), K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), n)), home.other(h, g, i, v, e)),
        find.other(rest, h, 1n+i, g, v, e, K.and.r(Fl.Block.is_at(b, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), n)))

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

def not.false(b: Bool, h: R.True(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the parts ps have the blocks cs for the home h
def Has(ps: List<&2, Fs.Part>, -h: Nt.Home, -cs: List<&2, Fl.Block>) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Fs.Part{g, bs}, rest}:
      N.Alt(R.P2({g == h : Nt.Home}, {bs == cs : List<&2, Fl.Block>}), Has(rest, h, cs))

def home.eq(h: Nt.Home, g: Nt.Home, +e: R.True(Nt.Home.is_eq(h, g))) -> {h == g : Nt.Home}:
  match h g:
    case Nt.Home.def{+s, +k} Nt.Home.def{+t, +j}:
      +a = {E.fn.eq(Nt.Fn.def{s, k, 0n}, Nt.Fn.def{t, j, 0n}, e) : {Nt.Fn.def{s, k, 0n} == Nt.Fn.def{t, j, 0n} : Nt.Fn}}
      Equal.cong(Nt.Fn, Nt.Home, f => Fn.home(f), Nt.Fn.def{s, k, 0n}, Nt.Fn.def{t, j, 0n}, a)
    case Nt.Home.def{+s, +k} Nt.Home.rt{}:
      K.ff({Nt.Home.def{s, k} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.def{+s, +k}:
      K.ff({Nt.Home.rt{} == Nt.Home.def{s, k} : Nt.Home}, e)
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}

# the blocks of the part cs, then the others, which have not the name f
def find.first(+cs: List<&2, Fl.Block>, +rest: List<&2, Fl.Block>, +f: Nt.Fn, h: {Fl.Block.find(rest, f) == None{} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find(List.append(&2, Fl.Block, cs, rest), f) == Fl.Block.find(cs, f) : Maybe<&2, Fl.Block>}:
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, cs, rest), f), Find.or(Fl.Block.find(cs, f), Fl.Block.find(rest, f)), Fl.Block.find(cs, f), find.append(cs, rest, f),
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(rest, f), None{}, h) : {Find.or(Fl.Block.find(cs, f), _) == Fl.Block.find(cs, f) : Maybe<&2, Fl.Block>}; or.none(Fl.Block.find(cs, f))))

# the blocks cs have not the name f, but the others can have it
def find.skip(+cs: List<&2, Fl.Block>, +rest: List<&2, Fl.Block>, +f: Nt.Fn, h: {Fl.Block.find(cs, f) == None{} : Maybe<&2, Fl.Block>}) -> {Fl.Block.find(List.append(&2, Fl.Block, cs, rest), f) == Fl.Block.find(rest, f) : Maybe<&2, Fl.Block>}:
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, cs, rest), f), Find.or(Fl.Block.find(cs, f), Fl.Block.find(rest, f)), Fl.Block.find(rest, f), find.append(cs, rest, f),
    (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, f), None{}, h) : {Find.or(_, Fl.Block.find(rest, f)) == Fl.Block.find(rest, f) : Maybe<&2, Fl.Block>}; {==}))

# what R.Parts.are_named says of the first part
def named.parts(+g: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +h: R.True(Fs.Parts.are_named(Con{Fs.Part{g, bs}, rest}))) ->
  R.P3({Fs.Parts.has(rest, g) == False{} : Bool}, R.True(Fs.Blocks.are_of(bs, g, 0n)), R.True(Fs.Parts.are_named(rest))):
  +a = Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))
  +b = Bool.not(Fs.Parts.has(rest, g))
  +c = Fs.Blocks.are_of(bs, g, 0n)
  +d = Fs.Parts.are_named(rest)
  +abc = {K.and.l(Bool.and(Bool.and(a, b), c), d, h) : R.True(Bool.and(Bool.and(a, b), c))}
  (not.false(Fs.Parts.has(rest, g), K.and.r(a, b, K.and.l(Bool.and(a, b), c, abc))), (K.and.r(Bool.and(a, b), c, abc), K.and.r(Bool.and(Bool.and(a, b), c), d, h)))

def or.false(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> R.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(R.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def none.con(+g: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +e: {Bool.or(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h)) == False{} : Bool},
  n: R.P3({Fs.Parts.has(rest, g) == False{} : Bool}, R.True(Fs.Blocks.are_of(bs, g, 0n)), R.True(Fs.Parts.are_named(rest))),
  k: {Fs.Parts.has(rest, h) == False{} : Bool} -> R.True(Fs.Parts.are_named(rest)) -> {Fl.Block.find(Fs.Parts.blocks(rest), Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}) ->
  {Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}:
  (_, m) = n
  (a, b) = m
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(rest), Nt.Home.fn(h, u)), None{},
    find.skip(bs, Fs.Parts.blocks(rest), Nt.Home.fn(h, u), find.other(bs, g, 0n, h, u, Ki.fst({Nt.Home.is_eq(g, h) == False{} : Bool}, {Fs.Parts.has(rest, h) == False{} : Bool}, or.false(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), e)), a)),
    k(Ki.snd({Nt.Home.is_eq(g, h) == False{} : Bool}, {Fs.Parts.has(rest, h) == False{} : Bool}, or.false(Nt.Home.is_eq(g, h), Fs.Parts.has(rest, h), e)), b))

# a home that is not there has no blocks
def parts.none(ps: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +e: {Fs.Parts.has(ps, h) == False{} : Bool}, +n: R.True(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest}:
      none.con(g, bs, rest, h, u, e, named.parts(g, bs, rest, n), i => j => parts.none(rest, h, u, i, j))

# what a program with the parts ps has for the home h
def At(-ps: List<&2, Fs.Part>, -h: Nt.Home, -u: Nat) -> Data:
  Sigma<&2, &2, List<&2, Fl.Block>, cs => R.P2(Has(ps, h, cs), {Fl.Block.find(Fs.Parts.blocks(ps), Nt.Home.fn(h, u)) == Fl.Block.find(cs, Nt.Home.fn(h, u)) : Maybe<&2, Fl.Block>})>

def find.later(+g: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, e: {Nt.Home.is_eq(g, h) == False{} : Bool}, o: R.True(Fs.Blocks.are_of(bs, g, 0n)), r: At(rest, h, u)) -> At(Con{Fs.Part{g, bs}, rest}, h, u):
  (+cs, q) = r
  (i, j) = q
  (cs, ((False{}, i), Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(rest), Nt.Home.fn(h, u)), Fl.Block.find(cs, Nt.Home.fn(h, u)),
    find.skip(bs, Fs.Parts.blocks(rest), Nt.Home.fn(h, u), find.other(bs, g, 0n, h, u, e, o)), j)))

# the first part has the home h (b), or another one has it
def find.if(b: Bool, +g: Nt.Home, +bs: List<&2, Fl.Block>, +rest: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +e: {Nt.Home.is_eq(g, h) == b : Bool}, c: R.True(Bool.or(b, Fs.Parts.has(rest, h))),
  n: R.P3({Fs.Parts.has(rest, g) == False{} : Bool}, R.True(Fs.Blocks.are_of(bs, g, 0n)), R.True(Fs.Parts.are_named(rest))), k: R.True(Fs.Parts.has(rest, h)) -> R.True(Fs.Parts.are_named(rest)) -> At(rest, h, u)) -> At(Con{Fs.Part{g, bs}, rest}, h, u):
  match b:
    case True{}:
      (a, m) = n
      (_, d) = m
      %home.eq(g, h, e) : At(Con{Fs.Part{g, bs}, rest}, _, u)
      (bs, ((True{}, ({==}, {==})), find.first(bs, Fs.Parts.blocks(rest), Nt.Home.fn(g, u), parts.none(rest, g, u, a, d))))
    case False{}:
      (_, m) = n
      (o, d) = m
      find.later(g, bs, rest, h, u, e, o, k(c, d))

# the program has the blocks of its parts
def parts.find(ps: List<&2, Fs.Part>, +h: Nt.Home, +u: Nat, +e: R.True(Fs.Parts.has(ps, h)), +n: R.True(Fs.Parts.are_named(ps))) -> At(ps, h, u):
  match ps:
    case Nil{}:
      K.ff(At(Nil{}, h, u), e)
    case Con{Fs.Part{+g, +bs}, +rest}:
      find.if(Nt.Home.is_eq(g, h), g, bs, rest, h, u, {==}, e, named.parts(g, bs, rest, n), i => j => parts.find(rest, h, u, i, j))
