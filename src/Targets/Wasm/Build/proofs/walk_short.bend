# Build: the names of a program lead to the homes of its functions
# =================================================================
#
# A full name says the home itself. A short one is the number of the function 0 of the home
# (Link/numbers.bend: Name.short), and this function is at its number. So the reader finds
# its full name there (Sp.Name.full).

import Base
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/num_known.bend as Nk
import ../spec.bend as Sp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ./walk_label.bend as Lb
import ./walk_read.bend as Rd
import ./walk_zip.bend as Zp

def Bs() -> Data:
  List<&2, Word(8n)>

def Named() -> Data:
  List<&2, Sp.Named>

# Full names
# ----------

# the reader leaves a full name as it is
def label.full(+h: Nt.Home, +u: Nat, +all: Named()) -> {Sp.Name.full(Lb.Label(h, u), all) == Lb.Label(h, u) : Bs()}:
  Equal.cong(Maybe<&2, Nat>, Bs(), m => Sp.Name.full.of(m, Lb.Label(h, u), all), Sp.Name.number(Lb.Label(h, u), 0n), None{}, Lb.label.number(h, u))

def label.right(+h: Nt.Home, +u: Nat, +all: Named()) -> {Sp.Name.home(Sp.Name.full(Lb.Label(h, u), all)) == h : Nt.Home}:
  %Equal.sym(Bs(), Sp.Name.full(Lb.Label(h, u), all), Lb.Label(h, u), label.full(h, u, all)) : {Sp.Name.home(_) == h : Nt.Home}
  Lb.label.home(h, u)

def full.right(ss: List<&2, Nu.Slot>, +i: U32, +all: Named()) -> Zp.Right(ss, Sp.Names.full(Rd.Fulls(ss, i), all), i):
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      (Sp.Name.full(Lb.Label(h, u), all), (Sp.Names.full(Rd.Fulls(rest, U32.inc(i)), all), ({==}, (label.right(h, u, all), full.right(rest, U32.inc(i), all)))))
    case Con{Nu.Slot.empty{}, +rest}:
      full.right(rest, U32.inc(i), all)

# Short names
# -----------

# among the names all, one finds the full name of the function 0 at its number
def First(-all: Named(), -l: Lk.Linked, h: Nt.Home, u: Nat) -> Data:
  match h u:
    case Nt.Home.def{s, k} 1n+_:
      {Sp.Names.at(all, U32.from_nat(U32.to_nat(Nu.Num.fn(l, Nt.Home.def{s, k}, 0n)))) == Some{Lb.Label(Nt.Home.def{s, k}, 0n)} : Maybe<&2, Bs()>}
    case _ _:
      Unit

# so for each home of the functions ss that has more than one
def Firsts(ss: List<&2, Nu.Slot>, -all: Named(), -l: Lk.Linked) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Nu.Slot.fn{h, u, _}, rest}:
      K.P2(First(all, l, h, u), Firsts(rest, all, l))
    case Con{Nu.Slot.empty{}, rest}:
      Firsts(rest, all, l)

def number.right(+h: Nt.Home, +n: Nat, +all: Named(), e: {Sp.Names.at(all, U32.from_nat(n)) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}) -> {Sp.Name.home(Sp.Name.full(Lk.Digits.put(Nu.Digits.of(n), Nil{}), all)) == h : Nt.Home}:
  +k = Lk.Digits.put(Nu.Digits.of(n), Nil{})
  %Equal.sym(Bs(), Sp.Name.full(k, all), Lb.Label(h, 0n), Equal.trans(Bs(), Sp.Name.full(k, all), Sp.Name.full.of(Some{n}, k, all), Lb.Label(h, 0n),
    Equal.cong(Maybe<&2, Nat>, Bs(), m => Sp.Name.full.of(m, k, all), Sp.Name.number(k, 0n), Some{n}, Lb.short.number(n)),
    Equal.cong(Maybe<&2, Bs()>, Bs(), m => Maybe.default(&2, Bs(), m, k), Sp.Names.at(all, U32.from_nat(n)), Some{Lb.Label(h, 0n)}, e))) : {Sp.Name.home(_) == h : Nt.Home}
  Lb.label.home(h, 0n)

def name.right(h: Nt.Home, u: Nat, +l: Lk.Linked, +all: Named(), f: First(all, l, h, u)) -> {Sp.Name.home(Sp.Name.full(Rd.Short(h, u, l), all)) == h : Nt.Home}:
  match h u:
    case Nt.Home.def{+s, +k} 0n:
      label.right(Nt.Home.def{s, k}, 0n, all)
    case Nt.Home.def{+s, +k} 1n+_:
      number.right(Nt.Home.def{s, k}, U32.to_nat(Nu.Num.fn(l, Nt.Home.def{s, k}, 0n)), all, f)
    case Nt.Home.rt{} +v:
      label.right(Nt.Home.rt{}, v, all)

def short.right(ss: List<&2, Nu.Slot>, +i: U32, +l: Lk.Linked, +all: Named(), f: Firsts(ss, all, l)) -> Zp.Right(ss, Sp.Names.full(Rd.Shorts(ss, i, l), all), i):
  match ss:
    case Nil{}:
      {==}
    case Con{Nu.Slot.fn{+h, +u, +b}, +rest}:
      (a, r) = f
      (Sp.Name.full(Rd.Short(h, u, l), all), (Sp.Names.full(Rd.Shorts(rest, U32.inc(i), l), all), ({==}, (name.right(h, u, l, all, a), short.right(rest, U32.inc(i), l, all, r)))))
    case Con{Nu.Slot.empty{}, +rest}:
      short.right(rest, U32.inc(i), l, all, f)

# The names at the numbers
# ------------------------

def slot.eq(+s: Nu.Slot, +t: Nu.Slot, e: {Some{s} == Some{t} : Maybe<&2, Nu.Slot>}) -> {s == t : Nu.Slot}:
  Equal.cong(Maybe<&2, Nu.Slot>, Nu.Slot, m => Maybe.default(&2, Nu.Slot, m, s), Some{s}, Some{t}, e)

# ss has more than p functions when it has the function p
def get.lt(ss: List<&2, Nu.Slot>, p: Nat, +s: Nu.Slot, e: {List.get(&2, Nu.Slot, ss, p) == Some{s} : Maybe<&2, Nu.Slot>}) -> {Nat.is_le(1n+p, List.length(&2, Nu.Slot, ss)) == True{} : Bool}:
  match ss p:
    case Nil{} +q:
      Nk.some.no({Nat.is_le(1n+q, 0n) == True{} : Bool}, Nu.Slot, s, e)
    case Con{_, +rest} 0n:
      Kt.le.of_zero(List.length(&2, Nu.Slot, rest))
    case Con{_, +rest} 1n+q:
      get.lt(rest, q, s, e)

def short.zero(h: Nt.Home, +l: Lk.Linked) -> {Rd.Short(h, 0n, l) == Lb.Label(h, 0n) : Bs()}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

# the number m comes before the number m + 1 + q
def next.ne(+m: Nat, +q: Nat, +h: {Nw.fits(32n, Nat.add(m, 1n+q)) == True{} : Bool}) -> {U32.is_eq(U32.from_nat(m), U32.from_nat(Nat.add(m, 1n+q))) == False{} : Bool}:
  Q.eq.sym(U32.from_nat(Nat.add(m, 1n+q)), U32.from_nat(m), False{},
    Zp.later.ne(m, Nat.add(m, 1n+q), (%Equal.sym(Nat, Nat.add(m, 1n+q), 1n+Nat.add(m, q), Kt.add.succ(m, q)) : {Nat.is_lt(m, _) == True{} : Bool}; Kt.le.lt(m, 1n+Nat.add(m, q), Kt.le.add(m, q))), h, Nw.fits.add(32n, m, 1n+q, h)))

# the function p of ss, which are at the numbers from m on, is the function 0 of h: so its
# name, at the number m + p, is the full one
def short.at(ss: List<&2, Nu.Slot>, p: Nat, +m: Nat, +h: Nt.Home, +b: Ob.Body, +l: Lk.Linked, +f: {Nw.fits(32n, Nat.add(m, List.length(&2, Nu.Slot, ss))) == True{} : Bool}, +e: {List.get(&2, Nu.Slot, ss, p) == Some{Nu.Slot.fn{h, 0n, b}} : Maybe<&2, Nu.Slot>}) ->
  {Sp.Names.at(Rd.Shorts(ss, U32.from_nat(m), l), U32.from_nat(Nat.add(m, p))) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}:
  match ss p:
    case Nil{} +q:
      Nk.some.no({None{} == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}, Nu.Slot, Nu.Slot.fn{h, 0n, b}, e)
    case Con{+s, +rest} 0n:
      %Equal.sym(Nu.Slot, s, Nu.Slot.fn{h, 0n, b}, slot.eq(s, Nu.Slot.fn{h, 0n, b}, e)) : {Sp.Names.at(Rd.Shorts(Con{_, rest}, U32.from_nat(m), l), U32.from_nat(Nat.add(m, 0n))) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}
      %Equal.sym(Nat, Nat.add(m, 0n), m, Kt.add.zero(m)) : {Sp.Names.at(Rd.Shorts(Con{Nu.Slot.fn{h, 0n, b}, rest}, U32.from_nat(m), l), U32.from_nat(_)) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}
      %Equal.sym(Bool, U32.is_eq(U32.from_nat(m), U32.from_nat(m)), True{}, Q.eq.same(U32.from_nat(m))) :
        {Sp.Names.at.if(_, Rd.Short(h, 0n, l), u => Sp.Names.at(Rd.Shorts(rest, U32.inc(U32.from_nat(m)), l), U32.from_nat(m))) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}
      Equal.cong(Bs(), Maybe<&2, Bs()>, k => Some{k}, Rd.Short(h, 0n, l), Lb.Label(h, 0n), short.zero(h, l))
    case Con{Nu.Slot.fn{+g, +v, +c}, +rest} 1n++q:
      +n = List.length(&2, Nu.Slot, rest)
      %Equal.sym(Bool, U32.is_eq(U32.from_nat(m), U32.from_nat(Nat.add(m, 1n+q))), False{}, next.ne(m, q, Nw.fits.le(32n, Nat.add(m, 1n+q), Nat.add(m, 1n+n), Kt.le.mono(m, 1n+q, 1n+n, Kt.le.succ(1n+q, n, get.lt(rest, q, Nu.Slot.fn{h, 0n, b}, e))), f))) :
        {Sp.Names.at.if(_, Rd.Short(g, v, l), u => Sp.Names.at(Rd.Shorts(rest, U32.inc(U32.from_nat(m)), l), U32.from_nat(Nat.add(m, 1n+q)))) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}
      %Equal.sym(Nat, Nat.add(m, 1n+q), 1n+Nat.add(m, q), Kt.add.succ(m, q)) : {Sp.Names.at(Rd.Shorts(rest, U32.from_nat(1n+m), l), U32.from_nat(_)) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}
      short.at(rest, q, 1n+m, h, b, l, Zp.fits.next(m, n, f), e)
    case Con{Nu.Slot.empty{}, +rest} 1n++q:
      %Equal.sym(Nat, Nat.add(m, 1n+q), 1n+Nat.add(m, q), Kt.add.succ(m, q)) : {Sp.Names.at(Rd.Shorts(rest, U32.from_nat(1n+m), l), U32.from_nat(_)) == Some{Lb.Label(h, 0n)} : Maybe<&2, Bs()>}
      short.at(rest, q, 1n+m, h, b, l, Zp.fits.next(m, List.length(&2, Nu.Slot, rest), f), e)

# Programs
# --------

# ss: the functions of the program l. each: the function 0 of a home is at its number, when
# the home has another one
def Each(ss: List<&2, Nu.Slot>, -all: List<&2, Nu.Slot>, -l: Lk.Linked) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Nu.Slot.fn{h, u, _}, rest}:
      K.P2(Sigma<&2, &2, Ob.Body, b => {List.get(&2, Nu.Slot, all, U32.to_nat(Nu.Num.fn(l, h, 0n))) == Some{Nu.Slot.fn{h, 0n, b}} : Maybe<&2, Nu.Slot>}>, Each(rest, all, l))
    case Con{Nu.Slot.empty{}, rest}:
      Each(rest, all, l)

# the same step by step, for variables: with a whole program for l, Bend would evaluate it
def each.con(+h: Nt.Home, +u: Nat, +b: Ob.Body, +rest: List<&2, Nu.Slot>, +all: List<&2, Nu.Slot>, +l: Lk.Linked, a: Sigma<&2, &2, Ob.Body, c => {List.get(&2, Nu.Slot, all, U32.to_nat(Nu.Num.fn(l, h, 0n))) == Some{Nu.Slot.fn{h, 0n, c}} : Maybe<&2, Nu.Slot>}>, r: Each(rest, all, l)) ->
  Each(Con{Nu.Slot.fn{h, u, b}, rest}, all, l):
  (a, r)

def each.skip(+rest: List<&2, Nu.Slot>, +all: List<&2, Nu.Slot>, +l: Lk.Linked, r: Each(rest, all, l)) -> Each(Con{Nu.Slot.empty{}, rest}, all, l):
  r

def first.of(h: Nt.Home, u: Nat, +ss: List<&2, Nu.Slot>, +l: Lk.Linked, +f: {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, e: Sigma<&2, &2, Ob.Body, b => {List.get(&2, Nu.Slot, ss, U32.to_nat(Nu.Num.fn(l, h, 0n))) == Some{Nu.Slot.fn{h, 0n, b}} : Maybe<&2, Nu.Slot>}>) ->
  First(Rd.Shorts(ss, 0, l), l, h, u):
  match h u:
    case Nt.Home.def{+s, +k} 0n:
      Unit{}
    case Nt.Home.def{+s, +k} 1n+_:
      (+b, g) = e
      short.at(ss, U32.to_nat(Nu.Num.fn(l, Nt.Home.def{s, k}, 0n)), 0n, Nt.Home.def{s, k}, b, l, f, g)
    case Nt.Home.rt{} _:
      Unit{}

def firsts.of(ms: List<&2, Nu.Slot>, +ss: List<&2, Nu.Slot>, +l: Lk.Linked, +f: {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, e: Each(ms, ss, l)) -> Firsts(ms, Rd.Shorts(ss, 0, l), l):
  match ms:
    case Nil{}:
      Unit{}
    case Con{Nu.Slot.fn{+h, +u, _}, +rest}:
      (a, r) = e
      (first.of(h, u, ss, l, f, a), firsts.of(rest, ss, l, f, r))
    case Con{Nu.Slot.empty{}, +rest}:
      firsts.of(rest, ss, l, f, e)

def right.if(b: Bool, +ss: List<&2, Nu.Slot>, +l: Lk.Linked, +f: {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, e: Each(ss, ss, l)) -> Zp.Right(ss, Sp.Names.full(Rd.Named.if(b, ss, l), Rd.Named.if(b, ss, l)), 0):
  match b:
    case True{}:
      full.right(ss, 0, Rd.Fulls(ss, 0))
    case False{}:
      short.right(ss, 0, l, Rd.Shorts(ss, 0, l), firsts.of(ss, ss, l, f, e))

# FACT: the names of the program l, read back, lead to the homes of its functions ss
def named.right(+ss: List<&2, Nu.Slot>, +l: Lk.Linked, +f: {Nw.fits(32n, List.length(&2, Nu.Slot, ss)) == True{} : Bool}, e: Each(ss, ss, l)) -> Zp.Right(ss, Sp.Names.full(Rd.Named.of(ss, l), Rd.Named.of(ss, l)), 0):
  right.if(Lk.Linked.is_full(l), ss, l, f, e)
