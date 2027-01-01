# Build: how many bytes the names of a program have
# =================================================
#
# A program whose full names are long has short ones: only the function 0 of a home has its
# full name, each other one the digits of a number. So a function has at most 48 bytes for
# its name, and a home 12 more than its own name has.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/num_func.bend as F
import ../../Link/proofs/num_edit.bend as E
import ../../Link/proofs/num_long.bend as Lo
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_parts.bend as P
import ../../Link/proofs/num_tiles.bend as Ti
import ../../Link/proofs/num_whole.bend as W
import ./status_most.bend as Sm
import ./plain_sum.bend as Ps
import ./plain_size.bend as Sz
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/turns.bend as Tu
import ../../../shared/backend.bend as Be

# Digits
# ------

def Digits(ds: List<&2, U32>) -> Nat:
  List.length(&2, U32, ds)

def twice.len(ds: List<&2, U32>, one: Bool) -> {Nat.is_le(Digits(Lk.Digits.twice(ds, one)), 1n+Digits(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      match one:
        case True{}:
          {==}
        case False{}:
          {==}
    case Con{+d, +rest}:
      twice.len(rest, U32.is_lt(57, U32.add(U32.add(d, U32.sub(d, 48)), Bool.to_u32(one))))

def bits.len(n: Nat, +x: U32) -> {Nat.is_le(Digits(Lk.Bits.digits(n, x)), 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +ds = Lk.Bits.digits(p, U32.shr(x))
      +o = Bool.not(Nm.Bit.is_zero(x))
      Li.lin([Digits(Lk.Digits.twice(ds, o)), Digits(ds), p], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, {==}, (twice.len(ds, o), (bits.len(p, U32.shr(x)), {==})))

# One name
# --------

# at most how many bytes the name of the function u of h takes, with the number of the
# function and its size. m: how many bytes the full name has
def Name.room(h: Nt.Home, u: Nat, m: Nat) -> Nat:
  match h u:
    case Nt.Home.def{_, _} 1n+_:
      Nu.n48()
    case _ _:
      10n+m

def Named(f: Lk.Func) -> Nat:
  match f:
    case Lk.Func{_, h, u, _, _, m, _, _}:
      Name.room(h, u, m)

def full.le(+i: U32, +m: Nat) -> {Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(m)), 10n+m) == True{} : Bool}:
  Li.lin([Lk.Uleb.room(i), Lk.Uleb.room(U32.from_nat(m)), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{5n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.v{2n}}, {==}, (Sm.room.le(5n, i), (Sm.room.le(5n, U32.from_nat(m)), {==})))

# over variables: with the digits in the sum the lowering (bend -o) and the Lean kernel compute them
def short.sum(+a: Nat, +m: Nat, h: {Nat.is_le(a, 10n+m) == True{} : Bool}, g: {Nat.is_le(m, Nu.n33()) == True{} : Bool}) -> {Nat.is_le(a, Nu.n48()) == True{} : Bool}:
  Li.lin([a, m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{10n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{Nu.n33()}}], Li.Ex.v{0n}, Li.Ex.k{Nu.n48()}, {==}, (h, (g, {==})))

def n33.is() -> {33n == Nu.n33() : Nat}:
  {==}

def bits.short(+x: U32) -> {Nat.is_le(Digits(Lk.Bits.digits(32n, x)), Nu.n33()) == True{} : Bool}:
  %n33.is() : {Nat.is_le(Digits(Lk.Bits.digits(32n, x)), _) == True{} : Bool}
  bits.len(32n, x)

def short.le(+i: U32, +x: U32) -> {Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(Digits(Lk.Bits.digits(32n, x)))), Nu.n48()) == True{} : Bool}:
  short.sum(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(Digits(Lk.Bits.digits(32n, x)))), Digits(Lk.Bits.digits(32n, x)), full.le(i, Digits(Lk.Bits.digits(32n, x))), bits.short(x))

# the digits of a short name, written out: the Lean kernel compares them only when they are the same text
def digits.some(+s: Nt.Side, +k: List<&2, Word(8n)>, -v: Nat, +a: U32, +ms: Hm.Homes<Lk.Member>) -> {Some{Lk.Bits.digits(32n, Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, ms), a, a, k)), 0n))} == Lk.Short.digits(Nt.Home.def{s, k}, 1n+v, a, ms) : Maybe<&2, List<&2, U32>>}:
  {==}

def size.some(+es: List<&2, U32>, -m: Nat) -> {Lk.Sized.room(Digits(es)) == Lk.Short.size(Some{es}, m) : Nat}:
  {==}

def one(h: Nt.Home, u: Nat, +i: U32, +a: U32, +m: Nat, +ms: Hm.Homes<Lk.Member>) -> {Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, ms), m)), Name.room(h, u, m)) == True{} : Bool}:
  match h u:
    case Nt.Home.def{+s, +k} 1n+v:
      %digits.some(s, k, v, a, ms) : {Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Short.size(_, m)), Nu.n48()) == True{} : Bool}
      %size.some(Lk.Bits.digits(32n, Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, ms), a, a, k)), 0n)), m) : {Nat.is_le(Nat.add(Lk.Uleb.room(i), _), Nu.n48()) == True{} : Bool}
      short.le(i, Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Hm.Homes.side(Lk.Member, s, ms), a, a, k)), 0n))
    case Nt.Home.def{_, _} 0n:
      full.le(i, m)
    case Nt.Home.rt{} 0n:
      full.le(i, m)
    case Nt.Home.rt{} 1n+_:
      full.le(i, m)

# All names
# ---------

def slots(ss: L.Ss(), +i: U32, +ms: Hm.Homes<Lk.Member>) -> {Nat.is_le(Lk.Slots.short.size(ss, i, ms), Ps.Ss(~Named, ss)) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      slots(rest, U32.inc(i), ms)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, +u, +a, _, +m, _, _}}, +rest}:
      +x = Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, ms), m))
      +y = Lk.Slots.short.size(rest, U32.inc(i), ms)
      Li.lin([x, Name.room(h, u, m), y, Ps.Ss(~Named, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (one(h, u, i, a, m, ms), (slots(rest, U32.inc(i), ms), {==})))

# FACT: the short names of the parts ps
def parts(ps: P.Ps(), +ms: Hm.Homes<Lk.Member>) -> {Nat.is_le(Lk.Parts.short.size(ps, ms), Ps.Ps(~Named, ps)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      Li.lin([Lk.Slots.short.size(ss, i, ms), Ps.Ss(~Named, ss), Lk.Parts.short.size(rest, ms), Ps.Ps(~Named, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (slots(ss, i, ms), (parts(rest, ms), {==})))

# FACT: when the names are full they have fewer than 2^26 bytes
def full(+l: Lk.Linked, e: {Lk.Sum.is_full(Lk.Linked.defs(l)) == True{} : Bool}) -> {N.fits(Nu.n26(), Lk.Sum.names(True{}, Lk.Linked.defs(l), l)) == True{} : Bool}:
  +s = Lk.Linked.defs(l)
  %Equal.sym(Nat, Lk.Sum.names(True{}, s, l), U32.to_nat(Ti.Long(s)), W.sum.names(s, l)) : {N.fits(Nu.n26(), _) == True{} : Bool}
  Lo.lt.few(Ti.Long(s), W.full.few(s, e))

# FACT: else they are short
def short(+l: Lk.Linked, +ps: P.Ps(), tl: {Lk.Linked.tail(l) == ps : P.Ps()}) -> {Nat.is_le(Lk.Sum.names(False{}, Lk.Linked.defs(l), l), Ps.Ps(~Named, ps)) == True{} : Bool}:
  %tl : {Nat.is_le(Lk.Sum.names(False{}, Lk.Linked.defs(l), l), Ps.Ps(~Named, _)) == True{} : Bool}
  parts(Lk.Linked.tail(l), Lk.Linked.members(l))

# The homes
# ---------

# what the name of a home adds
def Long(h: Nt.Home) -> Nat:
  match h:
    case Nt.Home.def{_, k}:
      12n+List.length(&2, Word(8n), k)
    case Nt.Home.rt{}:
      0n

def Names(ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Pt.Part{h, _}, rest}:
      Nat.add(Long(h), Names(rest))

# none of ps is the runtime
def Defs(ps: List<&2, Nb.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, _}, rest}:
      K.P2({Tu.Home.is_def(h) == True{} : Bool}, Defs(rest))

# the functions after the first one
def late(bs: List<&2, Ob.Body>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat) -> {Nat.is_le(Ps.Fs(~Named, F.Fns.of(bs, Nt.Home.def{s, k}, 1n+u, Nil{})), Nat.mul(Nu.n48(), List.length(&2, Ob.Body, bs))) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +x = Ps.Fs(~Named, F.Fns.of(rest, Nt.Home.def{s, k}, 1n+(1n+u), Nil{}))
      Li.lin([x, List.length(&2, Ob.Body, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n48(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n48()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n48(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (late(rest, s, k, 1n+u), {==}))

def home.of(bs: List<&2, Ob.Body>, +s: Nt.Side, +k: List<&2, Word(8n)>) -> {Nat.is_le(Ps.Fs(~Named, F.Fns.of(bs, Nt.Home.def{s, k}, 0n, Nil{})), Nat.add(Nat.mul(Nu.n48(), List.length(&2, Ob.Body, bs)), 12n+List.length(&2, Word(8n), k))) == True{} : Bool}:
  match bs:
    case Nil{}:
      Li.le.zero(12n+List.length(&2, Word(8n), k))
    case Con{_, +rest}:
      +x = Ps.Fs(~Named, F.Fns.of(rest, Nt.Home.def{s, k}, 1n, Nil{}))
      +n = List.length(&2, Word(8n), k)
      Li.lin([x, List.length(&2, Ob.Body, rest), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n48(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{2n}}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nu.n48(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{12n}, Li.Ex.v{2n}}}, {==}, (late(rest, s, k, 0n), {==}))

def home(h: Nt.Home, +o: Ob.Obj, d: {Tu.Home.is_def(h) == True{} : Bool}) -> {Nat.is_le(Ps.Home(~Named, h, o), Nat.add(Nat.mul(Nu.n48(), Lk.Obj.count(o)), Long(h))) == True{} : Bool}:
  match h:
    case Nt.Home.def{+s, +k}:
      %E.count.len(o) : {Nat.is_le(Ps.Home(~Named, Nt.Home.def{s, k}, o), Nat.add(Nat.mul(Nu.n48(), _), 12n+List.length(&2, Word(8n), k))) == True{} : Bool}
      home.of(Lk.Obj.bodies(o), s, k)
    case Nt.Home.rt{}:
      K.ff({Nat.is_le(Ps.Home(~Named, Nt.Home.rt{}, o), Nat.add(Nat.mul(Nu.n48(), Lk.Obj.count(o)), 0n)) == True{} : Bool}, d)

# FACT: the names of the homes ps
def homes(ps: List<&2, Nb.Part>, d: Defs(ps)) -> {Nat.is_le(Ps.Homes(~Named, ps), Nat.add(Nat.mul(Nu.n48(), Sz.Count(ps)), Names(ps))) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+h, +o}, +rest}:
      (a, r) = d
      Li.lin([Ps.Home(~Named, h, o), Lk.Obj.count(o), Long(h), Ps.Homes(~Named, rest), Sz.Count(rest), Names(rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{Nu.n48(), Li.Ex.v{1n}}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.add{Li.Ex.mul{Nu.n48(), Li.Ex.v{4n}}, Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{Nu.n48(), Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{5n}}}, {==}, (home(h, o, a), (homes(rest, r), {==})))
