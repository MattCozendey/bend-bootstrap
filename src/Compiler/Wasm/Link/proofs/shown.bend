# Link: the constructor that a word shows
# =======================================
#
# A test of a constructor asks its label and how many fields it has. A word shows one in
# a cell, bare, as an odd one, or as the constructor that a number is. So a test has five
# cases, and not one of each word.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ./look.bend as Lk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/numop.bend as Q
import ../../../Names/proof.bend as Np
import ./table.bend as Tb
import ./nums.bend as Nu
import ./rel.bend as Re
import ./special.bend as Sp
import ./fn_laws.bend as Zl0
import ./module_laws.bend as Zl1

type Way is Data:
  # the constructor k: with a cell of c fields; with no fields; an odd one
  Way.cell{k: List<&2, Word(8n)>, c: Nat}
  Way.bare{k: List<&2, Word(8n)>}
  Way.odd{k: List<&2, Word(8n)>}
  # a number, which is the special constructor s
  Way.own{s: Nt.Special}
  # none: whether its kind is no label, whether it is Data and no pointer, how many words its cell has
  Way.no{packed: Bool, plain: Bool, c: Maybe<&2, Nat>}

def Way.of(x: Nt.Wd) -> Way:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{k, c}, _, _, _}:
      Way.cell{k, c}
    case Nt.Wd.ptr{t, _, _, _}:
      Way.no{True{}, False{}, Some{Lk.Cell.count(t)}}
    case Nt.Wd.ctor{k}:
      Way.bare{k}
    case Nt.Wd.odd{k}:
      Way.odd{k}
    case Nt.Wd.nat{0n}:
      Way.own{Nt.Special.zero{}}
    case Nt.Wd.nat{1n+_}:
      Way.own{Nt.Special.succ{}}
    case Nt.Wd.word{0n, _}:
      Way.own{Nt.Special.wnil{}}
    case Nt.Wd.word{1n+_, _}:
      Way.own{Nt.Special.wcon{}}
    case Nt.Wd.u32{_}:
      Way.own{Nt.Special.u32{}}
    case Nt.Wd.lab{_}:
      Way.no{True{}, True{}, None{}}
    case Nt.Wd.rfl{}:
      Way.no{True{}, True{}, None{}}
    case Nt.Wd.arr{_, _, _, _}:
      Way.no{False{}, True{}, None{}}
    case _:
      Way.no{True{}, False{}, None{}}

def key(s: Nt.Special) -> List<&2, Word(8n)>:
  match s:
    case Nt.Special.zero{}:
      Nt.Name.zero()
    case Nt.Special.succ{}:
      Nt.Name.succ()
    case Nt.Special.wnil{}:
      Pg.Program.name.wnil()
    case Nt.Special.wcon{}:
      Pg.Program.name.wcon()
    case Nt.Special.u32{}:
      Nt.Name.u32()
    case Nt.Special.none{}:
      Nil{}

# the name of a special constructor
def name(s: Nt.Special) -> Maybe<&2, List<&2, Word(8n)>>:
  match s:
    case Nt.Special.none{}:
      None{}
    case +t:
      Some{key(t)}

def Way.label(w: Way) -> Maybe<&2, List<&2, Word(8n)>>:
  match w:
    case Way.cell{k, _}:
      Some{k}
    case Way.bare{k}:
      Some{k}
    case Way.odd{k}:
      Some{k}
    case Way.own{s}:
      name(s)
    case Way.no{_, _, _}:
      None{}

def Way.fields(w: Way) -> Nat:
  match w:
    case Way.cell{_, c}:
      c
    case Way.own{s}:
      Em.Special.count(s)
    case _:
      0n

# What the bits of a word tell
# ----------------------------

# it has the label j, and is no number
def Way.lab(w: Way, +j: List<&2, Word(8n)>) -> Bool:
  match w:
    case Way.own{_}:
      False{}
    case +v:
      Nt.Label.is(Way.label(v), j)

# its kind is no label
def Way.packed(w: Way) -> Bool:
  match w:
    case Way.own{_}:
      True{}
    case Way.no{p, _, _}:
      p
    case _:
      False{}

# it is Data and no pointer
def Way.plain(w: Way) -> Bool:
  match w:
    case Way.bare{_}:
      True{}
    case Way.own{_}:
      True{}
    case Way.no{_, d, _}:
      d
    case _:
      False{}

# its cell has i words
def Way.counts(w: Way, +i: Nat) -> Bool:
  match w:
    case Way.cell{_, c}:
      Nat.is_eq(c, i)
    case Way.no{_, _, Some{c}}:
      Nat.is_eq(c, i)
    case _:
      False{}

# it is a number, which is the special constructor j
def Way.is(w: Way, j: List<&2, Word(8n)>) -> Bool:
  match w:
    case Way.own{s}:
      Nt.Label.is(name(s), j)
    case _:
      False{}

# what the code finds of i fields: no cell has 16 or more
def Way.few(w: Way, i: Nat) -> Bool:
  match i:
    case 0n:
      Way.plain(w)
    case 1n+(+q):
      Bool.and(Way.counts(w, 1n+q), Nat.is_lt(q, 15n))

# What Native says of the tests
# -----------------------------

def Way.count(w: Way, +j: List<&2, Word(8n)>, +i: Nat) -> Maybe<&2, Bool>:
  match w:
    case Way.odd{_}:
      Some{False{}}
    case +v:
      Nt.Test.count.if(Nt.Label.is(Way.label(v), j), i, Way.fields(v))

def Way.exact(w: Way, +j: List<&2, Word(8n)>, +i: Nat) -> Maybe<&2, Bool>:
  match w:
    case Way.odd{_}:
      Some{False{}}
    case +v:
      Some{Bool.and(Nt.Label.is(Way.label(v), j), Nat.is_eq(i, Way.fields(v)))}

# a cell has 1 to 15 fields
def Way.Ok(w: Way) -> Data:
  match w:
    case Way.cell{_, +c}:
      K.P2({Nat.is_lt(0n, c) == True{} : Bool}, {Nat.is_lt(c, 16n) == True{} : Bool})
    case _:
      Unit

# x shows w: each test asks w alone
def Shows(+x: Nt.Wd, +y: Nt.Wd, +j: List<&2, Word(8n)>, +i: Nat, +w: Way) -> Data:
  K.P2(Way.Ok(w), K.P2({Nt.Test.calc(Nt.Test.ctor{j}, x, y) == Some{Nt.Label.is(Way.label(w), j)} : Maybe<&2, Bool>},
    K.P2({Nt.Test.calc(Nt.Test.count{j, i}, x, y) == Way.count(w, j, i) : Maybe<&2, Bool>}, {Nt.Test.calc(Nt.Test.exact{j, i}, x, y) == Way.exact(w, j, i) : Maybe<&2, Bool>})))

def shows(x: Nt.Wd, +y: Nt.Wd, +j: List<&2, Word(8n)>, +i: Nat, +n: Nu.Nums, o: Re.Ok(n, x)) -> Shows(x, y, j, i, Way.of(x)):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      (_, h) = o
      (_, h2) = h
      (h0, h3) = h2
      ((h0, h3), ({==}, ({==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.ctor{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.odd{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.lab{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.rfl{}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.opq{}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.nil{}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.nat{0n}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.nat{1n+_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.word{0n, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.word{1n+_, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.u32{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.fun{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.exp{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.none{}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.hdr{_, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.fwd{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.adr{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.num{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.slot{_, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.raw{_}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.flat{_, _}:
      (Unit{}, ({==}, ({==}, {==})))
    case Nt.Wd.arr{_, _, _, _}:
      (Unit{}, ({==}, ({==}, {==})))

def ran(ok: Bool, -m: Maybe<&2, Bool>, -b: Bool, e: {Nt.Test.run.if(ok, m) == Some{b} : Maybe<&2, Bool>}) -> {m == Some{b} : Maybe<&2, Bool>}:
  match ok:
    case True{}:
      e
    case False{}:
      K.none.some(Bool, {m == Some{b} : Maybe<&2, Bool>}, b, e)

# The special constructors
# ------------------------

# none of them has the label j
def Never(w: Way, +j: List<&2, Word(8n)>) -> Data:
  match w:
    case Way.own{s}:
      {Nt.Label.is(name(s), j) == False{} : Bool}
    case _:
      Unit

# whether one that has the label j has i fields is f
def Same(w: Way, +j: List<&2, Word(8n)>, +i: Nat, +f: Bool) -> Type:
  match w:
    case Way.own{+s}:
      {Nt.Label.is(name(s), j) == True{} : Bool} -> {Nat.is_eq(i, Em.Special.count(s)) == f : Bool}
    case _:
      Unit

def never.of(s: Nt.Special, +j: List<&2, Word(8n)>, o: Sp.Other(j)) -> {Nt.Label.is(name(s), j) == False{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      Sp.not.zero(j, o)
    case Nt.Special.succ{}:
      Sp.not.succ(j, o)
    case Nt.Special.wnil{}:
      Sp.not.wnil(j, o)
    case Nt.Special.wcon{}:
      Sp.not.wcon(j, o)
    case Nt.Special.u32{}:
      Sp.not.u32(j, o)
    case Nt.Special.none{}:
      {==}

def never(w: Way, +j: List<&2, Word(8n)>, o: Sp.Other(j)) -> Never(w, j):
  match w:
    case Way.own{s}:
      never.of(s, j, o)
    case Way.cell{_, _}:
      Unit{}
    case Way.bare{_}:
      Unit{}
    case Way.odd{_}:
      Unit{}
    case Way.no{_, _, _}:
      Unit{}

def label.eq(m: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>, h: {Nt.Label.is(m, j) == True{} : Bool}) -> {m == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match m:
    case Some{+k}:
      %Np.name.eq(k, j, h) : {Some{k} == Some{_} : Maybe<&2, List<&2, Word(8n)>>}
      {==}
    case None{}:
      K.ff({None{} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, h)

# its name alone tells how many fields it has
def count.of(s: Nt.Special, +j: List<&2, Word(8n)>, e: {name(s) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}) -> {Em.Special.count(Nt.Special.of(j)) == Em.Special.count(s) : Nat}:
  match s:
    case Nt.Special.zero{}:
      %K.some.inj(List<&2, Word(8n)>, Nt.Name.zero(), j, e) : {Em.Special.count(Nt.Special.of(_)) == 0n : Nat}
      {==}
    case Nt.Special.succ{}:
      %K.some.inj(List<&2, Word(8n)>, Nt.Name.succ(), j, e) : {Em.Special.count(Nt.Special.of(_)) == 1n : Nat}
      {==}
    case Nt.Special.wnil{}:
      %K.some.inj(List<&2, Word(8n)>, Pg.Program.name.wnil(), j, e) : {Em.Special.count(Nt.Special.of(_)) == 0n : Nat}
      {==}
    case Nt.Special.wcon{}:
      %K.some.inj(List<&2, Word(8n)>, Pg.Program.name.wcon(), j, e) : {Em.Special.count(Nt.Special.of(_)) == 2n : Nat}
      {==}
    case Nt.Special.u32{}:
      %K.some.inj(List<&2, Word(8n)>, Nt.Name.u32(), j, e) : {Em.Special.count(Nt.Special.of(_)) == 1n : Nat}
      {==}
    case Nt.Special.none{}:
      K.none.some(List<&2, Word(8n)>, {Em.Special.count(Nt.Special.of(j)) == 0n : Nat}, j, e)

def same(w: Way, +s: Nt.Special, +j: List<&2, Word(8n)>, +i: Nat, +f: Bool, +e: {name(s) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, +h: {Nat.is_eq(Em.Special.count(s), i) == f : Bool}) -> Same(w, j, i, f):
  match w:
    case Way.own{+t}:
      g =>
        %Equal.trans(Nat, Em.Special.count(s), Em.Special.count(Nt.Special.of(j)), Em.Special.count(t), Equal.sym(Nat, Em.Special.count(Nt.Special.of(j)), Em.Special.count(s), count.of(s, j, e)), count.of(t, j, label.eq(name(t), j, g))) : {Nat.is_eq(i, _) == f : Bool}
        Equal.trans(Bool, Nat.is_eq(i, Em.Special.count(s)), Nat.is_eq(Em.Special.count(s), i), f, Q.neq.sym(i, Em.Special.count(s)), h)
    case Way.cell{_, _}:
      Unit{}
    case Way.bare{_}:
      Unit{}
    case Way.odd{_}:
      Unit{}
    case Way.no{_, _, _}:
      Unit{}

# How many fields
# ---------------

def zero.ne(c: Nat, h: {Nat.is_lt(0n, c) == True{} : Bool}) -> {False{} == Nat.is_eq(0n, c) : Bool}:
  match c:
    case 0n:
      K.ff({False{} == Nat.is_eq(0n, 0n) : Bool}, h)
    case 1n+_:
      {==}

def big.ne(i: Nat, c: Nat, m: Nat, h: {Nat.is_lt(i, m) == False{} : Bool}, g: {Nat.is_lt(c, m) == True{} : Bool}) -> {False{} == Nat.is_eq(i, c) : Bool}:
  match i c m:
    case 0n 0n 0n:
      K.ff({False{} == Nat.is_eq(0n, 0n) : Bool}, g)
    case 0n 0n 1n+m0:
      K.ft({False{} == Nat.is_eq(0n, 0n) : Bool}, h)
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n++i0 1n++c0 0n:
      K.ff({False{} == Nat.is_eq(1n+i0, 1n+c0) : Bool}, g)
    case 1n+i0 1n+c0 1n+m0:
      big.ne(i0, c0, m0, h, g)

def few.cell(i: Nat, -k: List<&2, Word(8n)>, +c: Nat, o: Way.Ok(Way.cell{k, c})) -> {Way.few(Way.cell{k, c}, i) == Nat.is_eq(i, c) : Bool}:
  match i:
    case 0n:
      (h0, _) = o
      zero.ne(c, h0)
    case 1n+(+q):
      (_, +h) = o
      By.bool.of(Nat.is_lt(q, 15n), v => {Bool.and(Nat.is_eq(c, 1n+q), v) == Nat.is_eq(1n+q, c) : Bool}, _ => Equal.trans(Bool, Bool.and(Nat.is_eq(c, 1n+q), True{}), Nat.is_eq(c, 1n+q), Nat.is_eq(1n+q, c), K.and.t(Nat.is_eq(c, 1n+q)), Q.neq.sym(c, 1n+q)),
        g => Equal.trans(Bool, Bool.and(Nat.is_eq(c, 1n+q), False{}), False{}, Nat.is_eq(1n+q, c), K.and.f(Nat.is_eq(c, 1n+q)), big.ne(1n+q, c, 16n, g, h)))

def few.bare(i: Nat, -k: List<&2, Word(8n)>) -> {Way.few(Way.bare{k}, i) == Nat.is_eq(i, 0n) : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def few.odd(i: Nat, -k: List<&2, Word(8n)>) -> {Way.few(Way.odd{k}, i) == False{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def hit(c: Bool, -i: Nat, -j: Nat, -b: Bool, e: {Nt.Test.count.if(c, i, j) == Some{b} : Maybe<&2, Bool>}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      K.none.some(Bool, {False{} == True{} : Bool}, b, e)

def many(c: Bool, +i: Nat, +j: Nat, -b: Bool, e: {Nt.Test.count.if(c, i, j) == Some{b} : Maybe<&2, Bool>}) -> {Nat.is_eq(i, j) == b : Bool}:
  match c:
    case True{}:
      K.some.inj(Bool, Nat.is_eq(i, j), b, e)
    case False{}:
      K.none.some(Bool, {Nat.is_eq(i, j) == b : Bool}, b, e)

# The tests
# ---------

def ctor.any(w: Way, +j: List<&2, Word(8n)>, +b: Bool, v: Never(w, j), e: {Some{Nt.Label.is(Way.label(w), j)} == Some{b} : Maybe<&2, Bool>}) -> {Way.lab(w, j) == b : Bool}:
  match w:
    case Way.cell{k, c}:
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e)
    case Way.bare{k}:
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e)
    case Way.odd{k}:
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e)
    case Way.own{s}:
      %v : {_ == b : Bool}
      K.some.inj(Bool, Nt.Label.is(name(s), j), b, e)
    case Way.no{_, _, _}:
      K.some.inj(Bool, False{}, b, e)

def ctor.own(w: Way, +j: List<&2, Word(8n)>, +b: Bool, e: {Some{Nt.Label.is(Way.label(w), j)} == Some{b} : Maybe<&2, Bool>}) -> {Bool.or(Way.is(w, j), Way.lab(w, j)) == b : Bool}:
  match w:
    case Way.cell{k, c}:
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e)
    case Way.bare{k}:
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e)
    case Way.odd{k}:
      K.some.inj(Bool, Sd.Name.is_eq(k, j), b, e)
    case Way.own{+s}:
      Equal.trans(Bool, Bool.or(Nt.Label.is(name(s), j), False{}), Nt.Label.is(name(s), j), b, K.or.f(Nt.Label.is(name(s), j)), K.some.inj(Bool, Nt.Label.is(name(s), j), b, e))
    case Way.no{_, _, _}:
      K.some.inj(Bool, False{}, b, e)

def count.any(w: Way, +j: List<&2, Word(8n)>, +i: Nat, +b: Bool, o: Way.Ok(w), v: Never(w, j), e: {Way.count(w, j, i) == Some{b} : Maybe<&2, Bool>}) -> {Way.few(w, i) == b : Bool}:
  match w:
    case Way.cell{+k, +c}:
      Equal.trans(Bool, Way.few(Way.cell{k, c}, i), Nat.is_eq(i, c), b, few.cell(i, k, c, o), many(Sd.Name.is_eq(k, j), i, c, b, e))

    case Way.bare{+k}:
      Equal.trans(Bool, Way.few(Way.bare{k}, i), Nat.is_eq(i, 0n), b, few.bare(i, k), many(Sd.Name.is_eq(k, j), i, 0n, b, e))

    case Way.odd{+k}:
      Equal.trans(Bool, Way.few(Way.odd{k}, i), False{}, b, few.odd(i, k), K.some.inj(Bool, False{}, b, e))
    case Way.own{+s}:
      K.ff({Way.few(Way.own{s}, i) == b : Bool}, (%hit(Nt.Label.is(name(s), j), i, Em.Special.count(s), b, e) : {False{} == _ : Bool}; Equal.sym(Bool, Nt.Label.is(name(s), j), False{}, v)))
    case Way.no{p, d, c}:
      K.none.some(Bool, {Way.few(Way.no{p, d, c}, i) == b : Bool}, b, e)

# what the code of a special constructor with as many fields as it has, or not, gives
def or.few(f: Bool, p: Bool, q: Bool) -> Bool:
  match f:
    case True{}:
      Bool.or(p, q)
    case False{}:
      Bool.and(Bool.not(p), q)

def or.few.no(f: Bool, -q: Bool) -> {or.few(f, False{}, q) == q : Bool}:
  match f:
    case True{}:
      {==}
    case False{}:
      {==}

def or.few.yes(f: Bool, -q: Bool) -> {or.few(f, True{}, q) == f : Bool}:
  match f:
    case True{}:
      {==}
    case False{}:
      {==}

def count.own(w: Way, +j: List<&2, Word(8n)>, +i: Nat, +b: Bool, +f: Bool, o: Way.Ok(w), v: Same(w, j, i, f), +e: {Way.count(w, j, i) == Some{b} : Maybe<&2, Bool>}) -> {or.few(f, Way.packed(w), Way.few(w, i)) == b : Bool}:
  match w:
    case Way.cell{+k, +c}:
      Equal.trans(Bool, or.few(f, False{}, Way.few(Way.cell{k, c}, i)), Way.few(Way.cell{k, c}, i), b, or.few.no(f, Way.few(Way.cell{k, c}, i)), count.any(Way.cell{k, c}, j, i, b, o, Unit{}, e))
    case Way.bare{+k}:
      Equal.trans(Bool, or.few(f, False{}, Way.few(Way.bare{k}, i)), Way.few(Way.bare{k}, i), b, or.few.no(f, Way.few(Way.bare{k}, i)), count.any(Way.bare{k}, j, i, b, Unit{}, Unit{}, e))
    case Way.odd{+k}:
      Equal.trans(Bool, or.few(f, False{}, Way.few(Way.odd{k}, i)), Way.few(Way.odd{k}, i), b, or.few.no(f, Way.few(Way.odd{k}, i)), count.any(Way.odd{k}, j, i, b, Unit{}, Unit{}, e))
    case Way.own{+s}:
      Equal.trans(Bool, or.few(f, True{}, Way.few(Way.own{s}, i)), f, b, or.few.yes(f, Way.few(Way.own{s}, i)), (%v(hit(Nt.Label.is(name(s), j), i, Em.Special.count(s), b, e)) : {_ == b : Bool}; many(Nt.Label.is(name(s), j), i, Em.Special.count(s), b, e)))
    case Way.no{p, d, c}:
      K.none.some(Bool, {or.few(f, p, Way.few(Way.no{p, d, c}, i)) == b : Bool}, b, e)

def no.field(l: Bool, +t: Bool, v: {l == True{} : Bool} -> {t == False{} : Bool}) -> {False{} == Bool.and(l, t) : Bool}:
  match l:
    case True{}:
      Equal.sym(Bool, t, False{}, v({==}))
    case False{}:
      {==}

def exact.any(w: Way, +j: List<&2, Word(8n)>, +i: Nat, +b: Bool, o: Way.Ok(w), v: Same(w, j, i, False{}), e: {Way.exact(w, j, i) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Way.lab(w, j), Way.few(w, i)) == b : Bool}:
  match w:
    case Way.cell{+k, +c}:
      %Equal.sym(Bool, Way.few(Way.cell{k, c}, i), Nat.is_eq(i, c), few.cell(i, k, c, o)) : {Bool.and(Sd.Name.is_eq(k, j), _) == b : Bool}
      K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, c)), b, e)
    case Way.bare{+k}:
      %Equal.sym(Bool, Way.few(Way.bare{k}, i), Nat.is_eq(i, 0n), few.bare(i, k)) : {Bool.and(Sd.Name.is_eq(k, j), _) == b : Bool}
      K.some.inj(Bool, Bool.and(Sd.Name.is_eq(k, j), Nat.is_eq(i, 0n)), b, e)
    case Way.odd{+k}:
      %Equal.sym(Bool, Way.few(Way.odd{k}, i), False{}, few.odd(i, k)) : {Bool.and(Sd.Name.is_eq(k, j), _) == b : Bool}
      Equal.trans(Bool, Bool.and(Sd.Name.is_eq(k, j), False{}), False{}, b, K.and.f(Sd.Name.is_eq(k, j)), K.some.inj(Bool, False{}, b, e))
    case Way.own{+s}:
      Equal.trans(Bool, False{}, Bool.and(Nt.Label.is(name(s), j), Nat.is_eq(i, Em.Special.count(s))), b, no.field(Nt.Label.is(name(s), j), Nat.is_eq(i, Em.Special.count(s)), v), K.some.inj(Bool, Bool.and(Nt.Label.is(name(s), j), Nat.is_eq(i, Em.Special.count(s))), b, e))
    case Way.no{_, _, _}:
      K.some.inj(Bool, False{}, b, e)

def and.again(a: Bool, -b: Bool) -> {Bool.and(a, b) == Bool.and(a, Bool.and(a, b)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def is.field(l: Bool, +t: Bool, v: {l == True{} : Bool} -> {t == True{} : Bool}) -> {Bool.and(l, t) == Bool.and(Bool.or(l, False{}), True{}) : Bool}:
  match l:
    case True{}:
      v({==})
    case False{}:
      {==}

def exact.own(w: Way, +j: List<&2, Word(8n)>, +i: Nat, +b: Bool, o: Way.Ok(w), v: Same(w, j, i, True{}), e: {Way.exact(w, j, i) == Some{b} : Maybe<&2, Bool>}) -> {Bool.and(Bool.or(Way.is(w, j), Way.lab(w, j)), Bool.or(Way.packed(w), Bool.and(Way.lab(w, j), Way.few(w, i)))) == b : Bool}:
  match w:
    case Way.cell{+k, +c}:
      %and.again(Sd.Name.is_eq(k, j), Way.few(Way.cell{k, c}, i)) : {_ == b : Bool}
      exact.any(Way.cell{k, c}, j, i, b, o, Unit{}, e)
    case Way.bare{+k}:
      %and.again(Sd.Name.is_eq(k, j), Way.few(Way.bare{k}, i)) : {_ == b : Bool}
      exact.any(Way.bare{k}, j, i, b, Unit{}, Unit{}, e)
    case Way.odd{+k}:
      %and.again(Sd.Name.is_eq(k, j), Way.few(Way.odd{k}, i)) : {_ == b : Bool}
      exact.any(Way.odd{k}, j, i, b, Unit{}, Unit{}, e)
    case Way.own{+s}:
      %is.field(Nt.Label.is(name(s), j), Nat.is_eq(i, Em.Special.count(s)), v) : {_ == b : Bool}
      K.some.inj(Bool, Bool.and(Nt.Label.is(name(s), j), Nat.is_eq(i, Em.Special.count(s))), b, e)
    case Way.no{_, _, _}:
      K.some.inj(Bool, False{}, b, e)
