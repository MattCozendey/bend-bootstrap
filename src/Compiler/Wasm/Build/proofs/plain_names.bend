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
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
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

# Digits
# ------

def Digits(ds: List<&2, U32>) -> Nat:
  List.length(&2, U32, ds)

# One name
# --------

# at most how many bytes the name of the function u of h takes, with the number of the
# function and its size. m: how many bytes the full name has
def Name.room(h: Nt.Home, u: Nat, m: Nat) -> Nat:
  match h u:
    case Nt.Home.def{_, _} 1n+_:
      48n
    case _ _:
      10n+m

def full.le(+i: U32, +m: Nat) -> K.Yes(Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Sized.room(m)), 10n+m)):
  Li.le([Lk.Uleb.room(i), Lk.Uleb.room(U32.from_nat(m)), m], [Li.F{Li.V{0n}, Li.C{5n}}, Li.F{Li.V{1n}, Li.C{5n}}], Li.p.V(), Li.P{Li.C{10n}, Li.V{2n}}, (Sm.room.le(5n, i), (Sm.room.le(5n, U32.from_nat(m)), {==})))

def twice.len(ds: List<&2, U32>, one: Bool) -> K.Yes(Nat.is_le(Digits(Lk.Digits.twice(ds, one)), 1n+Digits(ds))):
  match ds:
    case Nil{}:
      match one:
        case True{}:
          {==}
        case False{}:
          {==}
    case Con{+d, +rest}:
      twice.len(rest, U32.is_lt(57, U32.add(U32.add(d, U32.sub(d, 48)), Bool.to_u32(one))))

def bits.len(n: Nat, +x: U32) -> K.Yes(Nat.is_le(Digits(Lk.Bits.digits(n, x)), 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      +ds = Lk.Bits.digits(p, U32.shr(x))
      +o = Bool.not(Nm.Bit.is_zero(x))
      Li.le([Digits(Lk.Digits.twice(ds, o)), Digits(ds), p], [Li.f.V7(), Li.F{Li.V{1n}, Li.P{Li.C{1n}, Li.V{2n}}}], Li.V{0n}, Li.P{Li.C{1n}, Li.P{Li.C{1n}, Li.V{2n}}}, (twice.len(ds, o), (bits.len(p, U32.shr(x)), {==})))

def one(h: Nt.Home, u: Nat, +i: U32, +a: U32, +m: Nat, +ms: Lk.Homes<Lk.Member>) -> K.Yes(Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, ms), m)), Name.room(h, u, m))):
  match h u:
    case Nt.Home.def{+s, +k} 1n+v:
      +t1 = Ob.Fns.at(Lk.Member.fns(Nm.Trie.find(Lk.Member, Lk.Homes.side(Lk.Member, s, ms), a, a, k)), 0n)
      %{{==} : {Some{Lk.Bits.digits(32n, t1)} == Lk.Short.digits(Nt.Home.def{s, k}, 1n+v, a, ms) : Maybe<&2, List<&2, U32>>}} : K.Yes(Nat.is_le(Nat.add(Lk.Uleb.room(i), Lk.Short.size(_, m)), 48n))
      %{{==} : {Lk.Sized.room(Digits(Lk.Bits.digits(32n, t1))) == Lk.Short.size(Some{Lk.Bits.digits(32n, t1)}, m) : Nat}} : K.Yes(Nat.is_le(Nat.add(Lk.Uleb.room(i), _), 48n))
      +t12 = Lk.Bits.digits(32n, t1)
      Li.le([Nat.add(Lk.Uleb.room(i), Lk.Sized.room(Digits(t12))), Digits(t12)], [Li.F{Li.V{0n}, Li.P{Li.C{10n}, Li.V{1n}}}, Li.F{Li.V{1n}, Li.C{33n}}], Li.V{0n}, Li.C{48n}, (full.le(i, Digits(t12)), (bits.len(32n, t1), {==})))
    case _ 0n:
      full.le(i, m)
    case Nt.Home.rt{} 1n+_:
      full.le(i, m)

def Named(f: Lk.Func) -> Nat:
  match f:
    case Lk.Func{_, h, u, _, _, m, _, _}:
      Name.room(h, u, m)

# All names
# ---------

def slots(ss: L.Ss(), +i: U32, +ms: Lk.Homes<Lk.Member>) -> K.Yes(Nat.is_le(Lk.Slots.short.size(ss, i, ms), Ps.Ss(~Named, ss))):
  match ss:
    case Nil{}:
      {==}
    case Con{Lk.Slot.free{}, +rest}:
      slots(rest, U32.inc(i), ms)
    case Con{Lk.Slot.fn{Lk.Func{_, +h, +u, +a, _, +m, _, _}}, +rest}:
      +x = Nat.add(Lk.Uleb.room(i), Lk.Short.size(Lk.Short.digits(h, u, a, ms), m))
      +y = Lk.Slots.short.size(rest, U32.inc(i), ms)
      Li.le([x, Name.room(h, u, m), y, Ps.Ss(~Named, rest)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (one(h, u, i, a, m, ms), (slots(rest, U32.inc(i), ms), {==})))

# FACT: the short names of the parts ps
def parts(ps: P.Ps(), +ms: Lk.Homes<Lk.Member>) -> K.Yes(Nat.is_le(Lk.Parts.short.size(ps, ms), Ps.Ps(~Named, ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Lk.Part{_, +i, +ss}, +rest}:
      Li.le([Lk.Slots.short.size(ss, i, ms), Ps.Ss(~Named, ss), Lk.Parts.short.size(rest, ms), Ps.Ps(~Named, rest)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (slots(ss, i, ms), (parts(rest, ms), {==})))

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
    case Con{Nb.Part{h, _}, rest}:
      Nat.add(Long(h), Names(rest))

# none of ps is the runtime
def Defs(ps: List<&2, Nb.Part>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, _}, rest}:
      K.P2(K.Yes(E.Def.is(h)), Defs(rest))

# the functions after the first one
def late(bs: List<&2, Ob.Body>, +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat) -> K.Yes(Nat.is_le(Ps.Fs(~Named, F.Fns.of(bs, Nt.Home.def{s, k}, 1n+u, Nil{})), Nat.mul(48n, List.length(&2, Ob.Body, bs)))):
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +x = Ps.Fs(~Named, F.Fns.of(rest, Nt.Home.def{s, k}, 1n+(1n+u), Nil{}))
      Li.le([x, List.length(&2, Ob.Body, rest)], [Li.F{Li.V{0n}, Li.M{48n, Li.V{1n}}}], Li.P{Li.C{48n}, Li.V{0n}}, Li.M{48n, Li.P{Li.C{1n}, Li.V{1n}}}, (late(rest, s, k, 1n+u), {==}))

# FACT: the names of the homes ps
def homes(ps: List<&2, Nb.Part>, d: Defs(ps)) -> K.Yes(Nat.is_le(Ps.Homes(~Named, ps), Nat.add(Nat.mul(48n, Sz.Count(ps)), Names(ps)))):
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      (a, r) = d
      Li.le([Ps.Home(~Named, h, o), Lk.Obj.count(o), Long(h), Ps.Homes(~Named, rest), Sz.Count(rest), Names(rest)], [Li.F{Li.V{0n}, Li.P{Li.M{48n, Li.V{1n}}, Li.V{2n}}}, Li.F{Li.V{3n}, Li.P{Li.M{48n, Li.V{4n}}, Li.V{5n}}}], Li.P{Li.V{0n}, Li.V{3n}}, Li.P{Li.M{48n, Li.P{Li.V{1n}, Li.V{4n}}}, Li.P{Li.V{2n}, Li.V{5n}}}, ({\{Nt.Home.def: +s => +k => d2 => (%E.count.len(o) : K.Yes(Nat.is_le(Ps.Home(~Named, Nt.Home.def{s, k}, o), Nat.add(Nat.mul(48n, _), 12n+List.length(&2, Word(8n), k)))); {\{Nil: K.le.of_zero(12n+List.length(&2, Word(8n), k)); \{Con: _ => +rest2 => (+x = Ps.Fs(~Named, F.Fns.of(rest2, Nt.Home.def{s, k}, 1n, Nil{})); +n = List.length(&2, Word(8n), k); Li.le([x, List.length(&2, Ob.Body, rest2), n], [Li.F{Li.V{0n}, Li.M{48n, Li.V{1n}}}], Li.P{Li.P{Li.C{12n}, Li.V{2n}}, Li.V{0n}}, Li.P{Li.M{48n, Li.P{Li.C{1n}, Li.V{1n}}}, Li.P{Li.C{12n}, Li.V{2n}}}, (late(rest2, s, k, 0n), {==}))); \{}}} : @bs2: List<&2, Ob.Body> -> K.Yes(Nat.is_le(Ps.Fs(~Named, F.Fns.of(bs2, Nt.Home.def{s, k}, 0n, Nil{})), Nat.add(Nat.mul(48n, List.length(&2, Ob.Body, bs2)), 12n+List.length(&2, Word(8n), k))))}(Lk.Obj.bodies(o))); \{Nt.Home.rt: d2 => K.ff(K.Yes(Nat.is_le(Ps.Home(~Named, Nt.Home.rt{}, o), Nat.add(Nat.mul(48n, Lk.Obj.count(o)), 0n))), d2); \{}}} : @h2: Nt.Home -> @d2: K.Yes(E.Def.is(h2)) -> K.Yes(Nat.is_le(Ps.Home(~Named, h2, o), Nat.add(Nat.mul(48n, Lk.Obj.count(o)), Long(h2))))}(h, a), (homes(rest, r), {==})))
