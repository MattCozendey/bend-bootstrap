# lanes: the links of the new offers
# ==================================
#
# After Record of all entries the slice says of each new entry what S.Offers.at of ./lanes_state.bend asks: the record and the phase 0 for a frame that waits, and 0 and 4 for one that does not. The links are the words
# from lk on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_make_numbers.bend as Mn
import ./lanes_state.bend as S
import ./lanes_steps_known.bend as Kn
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs

# Places
# ------

# the link q of the slice
def Link(+lk: Nat, +q: Nat) -> U32:
  Gr.U(Nat.add(lk, q))

# the links have 32 bits, and are none of the registers
def Links(+lk: Nat) -> Data:
  K.P2(Pc.Fits(Nat.add(lk, 128n)), Gc.Le(64n, lk))

def fits(+lk: Nat, +q: Nat, h: Links(lk), +l: Gc.Le(1n+q, 128n)) -> Pc.Fits(Nat.add(lk, q)):
  (f, _) = h
  N.fits.le(Nu.n32(), Nat.add(lk, q), Nat.add(lk, 128n), Li.le([lk, q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, (l, Unit{}), {==}), f)

# two links
def apart(+lk: Nat, +p: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+p, 128n), +le: Gc.Le(1n+q, p)) -> {U32.is_eq(Link(lk, p), Link(lk, q)) == False{} : Bool}:
  +i = Nat.add(lk, q)
  +j = Nat.add(lk, p)
  Q.eq.sym(Gr.U(i), Gr.U(j), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(i), Gr.U(j)), i, j, fits(lk, q, h, K.le.trans(1n+q, p, 128n, le, K.le.trans(p, 1n+p, 128n, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), l))), fits(lk, p, h, l),
    K.le.lt(i, j, Li.le([lk, q, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (le, Unit{}), {==})), {==}))

# the link of the entry n, with its record, and the one with its phase
def Rec(+n: Nat) -> Nat:
  Nat.add(64n, Nat.double(n))

def Phase(+n: Nat) -> Nat:
  Nat.add(65n, Nat.double(n))

def shift(+n: Nat) -> {U32.shln(Gr.U(n), 1n) == Gr.U(Nat.double(n)) : U32}:
  Mn.left(1n, n)

def rec.is(+lk: Nat, +n: Nat) -> {Rc.Rec.at(Gr.U(lk), Gr.U(n)) == Link(lk, Rec(n)) : U32}:
  %Equal.sym(U32, U32.shln(Gr.U(n), 1n), Gr.U(Nat.double(n)), shift(n)) : {U32.add(Gr.U(lk), U32.add(64, _)) == Link(lk, Rec(n)) : U32}
  %Gr.nat(64n, Nat.double(n)) : {U32.add(Gr.U(lk), _) == Link(lk, Rec(n)) : U32}
  Equal.sym(U32, Link(lk, Rec(n)), U32.add(Gr.U(lk), Gr.U(Rec(n))), Gr.nat(lk, Rec(n)))

def phase.is(+lk: Nat, +n: Nat) -> {Rc.Phase.at(Gr.U(lk), Gr.U(n)) == Link(lk, Phase(n)) : U32}:
  %Equal.sym(U32, U32.shln(Gr.U(n), 1n), Gr.U(Nat.double(n)), shift(n)) : {U32.add(Gr.U(lk), U32.add(65, _)) == Link(lk, Phase(n)) : U32}
  %Gr.nat(65n, Nat.double(n)) : {U32.add(Gr.U(lk), _) == Link(lk, Phase(n)) : U32}
  Equal.sym(U32, Link(lk, Phase(n)), U32.add(Gr.U(lk), Gr.U(Phase(n))), Gr.nat(lk, Phase(n)))

# What a record keeps
# -------------------

def low.reg(+lk: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+q, 128n)) -> {U32.is_eq(16, Link(lk, q)) == False{} : Bool}:
  (_, +lo) = h
  +j = Nat.add(lk, q)
  Vw.u.ne.if(U32.is_eq(Gr.U(16n), Gr.U(j)), 16n, j, {==}, fits(lk, q, h, l), K.le.lt(16n, j, K.le.trans(17n, 64n, j, {==}, K.le.trans(64n, lk, j, lo, K.le.add(lk, q)))), {==})

def no(+b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# the link q is before those of the entry n, or behind those of all entries
def Out(+n: Nat, +q: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+q, Rec(n)), Gc.And(Gc.Le(80n, q), Gc.Le(1n+q, 128n)))

def before(+n: Nat, +q: Nat, +l: Gc.Le(1n+n, 8n), +le: Gc.Le(1n+q, Rec(n))) -> Gc.Le(1n+q, 128n):
  Li.le([n, q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}, (l, (l, (le, Unit{}))), {==})

def few(+n: Nat, +l: Gc.Le(1n+n, 8n)) -> Gc.Le(1n+Phase(n), 128n):
  Li.le([n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (l, (l, Unit{})), {==})

def rec.low(+lk: Nat, +n: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n), +le: Gc.Le(1n+q, Rec(n))) -> {Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, q))) == True{} : Bool}:
  %Equal.sym(U32, Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, Rec(n)), rec.is(lk, n)) : {Bool.not(U32.is_eq(_, Link(lk, q))) == True{} : Bool}
  no(U32.is_eq(Link(lk, Rec(n)), Link(lk, q)), apart(lk, Rec(n), q, h, K.le.trans(1n+Rec(n), 1n+Phase(n), 128n, Li.le([Nat.double(n)], [], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.a{Li.E.k{66n}, Li.E.v{0n}}, Unit{}, {==}), few(n, l)), le))

def phase.low(+lk: Nat, +n: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n), +le: Gc.Le(1n+q, Rec(n))) -> {Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, q))) == True{} : Bool}:
  %Equal.sym(U32, Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, Phase(n)), phase.is(lk, n)) : {Bool.not(U32.is_eq(_, Link(lk, q))) == True{} : Bool}
  no(U32.is_eq(Link(lk, Phase(n)), Link(lk, q)), apart(lk, Phase(n), q, h, few(n, l), K.le.trans(1n+q, Rec(n), Phase(n), le, Li.le([Nat.double(n)], [], Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Unit{}, {==}))))

def after(+n: Nat, +q: Nat, +l: Gc.Le(1n+n, 8n), +a: Gc.Le(80n, q)) -> Gc.Le(1n+Phase(n), q):
  Li.le([n, q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.k{80n}, Li.E.v{1n}}], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.v{1n}, (l, (l, (a, Unit{}))), {==})

def rec.no(+lk: Nat, +n: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n), o: Out(n, q)) -> {Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, q))) == True{} : Bool}:
  match o:
    case Inl{le}:
      rec.low(lk, n, q, h, l, le)
    case Inr{Tuple{+a, +b}}:
      %Equal.sym(U32, Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, Rec(n)), rec.is(lk, n)) : {Bool.not(U32.is_eq(_, Link(lk, q))) == True{} : Bool}
      no(U32.is_eq(Link(lk, Rec(n)), Link(lk, q)), Q.eq.sym(Link(lk, q), Link(lk, Rec(n)), False{}, apart(lk, q, Rec(n), h, b, K.le.trans(1n+Rec(n), 1n+Phase(n), q, Li.le([Nat.double(n)], [], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.a{Li.E.k{66n}, Li.E.v{0n}}, Unit{}, {==}), after(n, q, l, a)))))

def phase.no(+lk: Nat, +n: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n), o: Out(n, q)) -> {Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, q))) == True{} : Bool}:
  match o:
    case Inl{le}:
      phase.low(lk, n, q, h, l, le)
    case Inr{Tuple{+a, +b}}:
      %Equal.sym(U32, Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, Phase(n)), phase.is(lk, n)) : {Bool.not(U32.is_eq(_, Link(lk, q))) == True{} : Bool}
      no(U32.is_eq(Link(lk, Phase(n)), Link(lk, q)), Q.eq.sym(Link(lk, q), Link(lk, Phase(n)), False{}, apart(lk, q, Phase(n), h, b, after(n, q, l, a))))

def out.few(+n: Nat, +q: Nat, +l: Gc.Le(1n+n, 8n), o: Out(n, q)) -> Gc.Le(1n+q, 128n):
  match o:
    case Inl{le}:
      before(n, q, l, le)
    case Inr{Tuple{_, b}}:
      b

# the writes of the entry n are to none of these links
def one.not(e: Rs.One, +lk: Nat, +n: Nat, +a: Nat, +q: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n), +le: Out(n, q)) -> {St.Not(Rs.One.recs(e, Gr.U(lk), Gr.U(n), a), 0, Link(lk, q)) == True{} : Bool}:
  match e:
    case Rs.One{False{}, _, _, _, _, _, _}:
      {==}
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      +x = Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, q)))
      +y = Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, q)))
      K.and.i(x, Bool.and(y, True{}), phase.no(lk, n, q, h, l, le), K.and.i(y, True{}, rec.no(lk, n, q, h, l, le), {==}))
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      +x = Bool.not(U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, q)))
      +y = Bool.not(U32.is_eq(Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, q)))
      +px = phase.no(lk, n, q, h, l, le)
      +py = rec.no(lk, n, q, h, l, le)
      +w = {Bool.and(y, Bool.and(x, Bool.and(y, True{}))) : Bool}
      K.and.i(Bool.not(U32.is_eq(16, Link(lk, q))), Bool.and(x, w), no(U32.is_eq(16, Link(lk, q)), low.reg(lk, q, h, out.few(n, q, l, le))), K.and.i(x, w, px, K.and.i(y, Bool.and(x, Bool.and(y, True{})), py, K.and.i(x, Bool.and(y, True{}), px, K.and.i(y, True{}, py, {==})))))

def out.next(+n: Nat, +q: Nat, o: Out(n, q)) -> Out(1n+n, q):
  match o:
    case Inl{le}:
      Inl{K.le.trans(1n+q, Rec(n), Rec(1n+n), le, Li.le([n], [], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Unit{}, {==}))}
    case Inr{b}:
      Inr{b}

def inc.is(+n: Nat, +l: Gc.Le(1n+n, 8n)) -> {U32.inc(Gr.U(n)) == Gr.U(1n+n) : U32}:
  Equal.trans(U32, U32.inc(Gr.U(n)), U32.add(Gr.U(n), 1), Gr.U(1n+n), Equal.sym(U32, U32.add(Gr.U(n), 1), U32.inc(Gr.U(n)), Oi.u32.inc_eq(Gr.U(n))), (%K.add.comm(n, 1n) : {U32.add(Gr.U(n), 1) == Gr.U(_) : U32}; Equal.sym(U32, Gr.U(Nat.add(n, 1n)), U32.add(Gr.U(n), 1), Gr.nat(n, 1n))))

# how many entries there are
def Count(es: Rs.Ones()) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Count(rest)

def head(+n: Nat, +k: Nat, +l: Gc.Le(Nat.add(n, 1n+k), 8n)) -> Gc.Le(1n+n, 8n):
  Li.le([n, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}, (l, Unit{}), {==})

def tail(+n: Nat, +k: Nat, +l: Gc.Le(Nat.add(n, 1n+k), 8n)) -> Gc.Le(Nat.add(1n+n, k), 8n):
  Li.le([n, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{8n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{8n}, (l, Unit{}), {==})

# LEMMA: the links before those of the entry n and behind those of all stay, when the entries from n on get their records
def kept(es: Rs.Ones(), +lk: Nat, +n: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +q: Nat, +h: Links(lk), +l: Gc.Le(Nat.add(n, Count(es)), 8n), +o: Out(n, q)) -> {St.Get(Rs.All(es, Gr.U(lk), Gr.U(n), a, cs), bs, 0, Link(lk, q)) == St.Get(cs, bs, 0, Link(lk, q)) : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +l1 = head(n, Count(rest), l)
      +ps = Rs.One.recs(e, Gr.U(lk), Gr.U(n), a)
      %Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), inc.is(n, l1)) : {St.Get(Rs.All(rest, Gr.U(lk), _, Rs.Next(e, a), Kn.Over(ps, cs)), bs, 0, Link(lk, q)) == St.Get(cs, bs, 0, Link(lk, q)) : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, St.Get(Rs.All(rest, Gr.U(lk), Gr.U(1n+n), Rs.Next(e, a), Kn.Over(ps, cs)), bs, 0, Link(lk, q)), St.Get(Kn.Over(ps, cs), bs, 0, Link(lk, q)), St.Get(cs, bs, 0, Link(lk, q)),
        kept(rest, lk, 1n+n, Rs.Next(e, a), Kn.Over(ps, cs), bs, q, h, tail(n, Count(rest), l), out.next(n, q, o)), Kn.not.over(ps, cs, bs, 0, Link(lk, q), one.not(e, lk, n, a, q, h, l1, o)))

# The new entries
# ---------------

# a frame that gets its entry now: the offer o, or the frame f, which is none. m, c, fl, fh, fw: as One of ./lanes_records.bend
type New is Data:
  New.offer{o: S.Offer, fs: S.Frames(), m: Nat, c: Nat, fl: U32, fh: U32, fw: U32}
  New.closed{f: Fl.Frame, fs: S.Frames(), m: Nat, c: Nat, fl: U32, fh: U32, fw: U32}

def News() -> Data:
  List<&2, New>

def New.one(x: New) -> Rs.One:
  match x:
    case New.offer{_, _, m, c, fl, fh, fw}:
      Rs.One{True{}, True{}, m, c, fl, fh, fw}
    case New.closed{_, _, m, c, fl, fh, fw}:
      Rs.One{True{}, False{}, m, c, fl, fh, fw}

def New.entry(x: New, +a: Nat) -> S.Entry:
  match x:
    case New.offer{o, fs, _, _, _, _, _}:
      S.Entry{a, o, S.Phase.open{}, fs}
    case New.closed{f, fs, _, _, _, _, _}:
      S.Entry.closed{f, fs}

def Ones(xs: News()) -> Rs.Ones():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{New.one(x), Ones(rest)}

# the entries, whose records are from the word a on
def Entries(xs: News(), +a: Nat) -> List<&2, S.Entry>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Con{New.entry(x, a), Entries(rest, Rs.Next(New.one(x), a))}

# as S.Offers.at, on the known words
def Said(+cs: St.Stores(), +bs: Mm.Buffers, +lk: Nat, +i: U32, +x: U32) -> Data:
  {St.Get(cs, bs, 0, U32.add(Gr.U(lk), i)) == Some{x} : Maybe<&2, U32>}

def Offers(es: List<&2, S.Entry>, +cs: St.Stores(), +bs: Mm.Buffers, +lk: Nat, +i: U32) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Gc.And(Gc.And(Said(cs, bs, lk, i, 0), Said(cs, bs, lk, U32.inc(i), 4)), Offers(rest, cs, bs, lk, U32.add(i, 2)))
    case Con{S.Entry{+id, _, p, _}, rest}:
      Gc.And(Gc.And(Said(cs, bs, lk, i, S.Bytes(id)), Said(cs, bs, lk, U32.inc(i), S.Phase.number(p))), Offers(rest, cs, bs, lk, U32.add(i, 2)))

# the words of the record and of the phase
def Given(x: New, +a: Nat) -> U32:
  match x:
    case New.offer{_, _, _, _, _, _, _}:
      S.Bytes(a)
    case New.closed{_, _, _, _, _, _, _}:
      0

def Way(x: New) -> U32:
  match x:
    case New.offer{_, _, _, _, _, _, _}:
      0
    case New.closed{_, _, _, _, _, _, _}:
      4

# the record is not where the phase is
def pr(+lk: Nat, +n: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n)) -> {U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Rc.Rec.at(Gr.U(lk), Gr.U(n))) == False{} : Bool}:
  %Equal.sym(U32, Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, Phase(n)), phase.is(lk, n)) : {U32.is_eq(_, Rc.Rec.at(Gr.U(lk), Gr.U(n))) == False{} : Bool}
  %Equal.sym(U32, Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, Rec(n)), rec.is(lk, n)) : {U32.is_eq(Link(lk, Phase(n)), _) == False{} : Bool}
  apart(lk, Phase(n), Rec(n), h, few(n, l), K.le.refl(1n+Rec(n)))

def reg.no(+lk: Nat, +n: Nat, +h: Links(lk), +l: Gc.Le(1n+n, 8n)) -> Gc.And({U32.is_eq(16, Rc.Rec.at(Gr.U(lk), Gr.U(n))) == False{} : Bool}, {U32.is_eq(16, Rc.Phase.at(Gr.U(lk), Gr.U(n))) == False{} : Bool}):
  ((%Equal.sym(U32, Rc.Rec.at(Gr.U(lk), Gr.U(n)), Link(lk, Rec(n)), rec.is(lk, n)) : {U32.is_eq(16, _) == False{} : Bool}; low.reg(lk, Rec(n), h, K.le.trans(1n+Rec(n), 1n+Phase(n), 128n, Li.le([Nat.double(n)], [], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.a{Li.E.k{66n}, Li.E.v{0n}}, Unit{}, {==}), few(n, l)))),
    (%Equal.sym(U32, Rc.Phase.at(Gr.U(lk), Gr.U(n)), Link(lk, Phase(n)), phase.is(lk, n)) : {U32.is_eq(16, _) == False{} : Bool}; low.reg(lk, Phase(n), h, few(n, l))))

# a read under writes that are apart
def under(+j: U32, +y: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +x: U32, ne: {U32.is_eq(j, i) == False{} : Bool}, h: {St.Get(cs, bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> {St.Get(Con{St.Store{0, j, y}, cs}, bs, 0, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, ne) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, St.Get(cs, bs, 0, i)) == Some{x} : Maybe<&2, U32>}
  h

def top(+j: U32, +y: U32, +cs: St.Stores(), +bs: Mm.Buffers) -> {St.Get(Con{St.Store{0, j, y}, cs}, bs, 0, j) == Some{y} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(j, j), True{}, Q.eq.same(j)) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, St.Get(cs, bs, 0, j)) == Some{y} : Maybe<&2, U32>}
  {==}

def two(x: New, +lk: Nat, +n: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +np: {U32.is_eq(Rc.Phase.at(Gr.U(lk), Gr.U(n)), Rc.Rec.at(Gr.U(lk), Gr.U(n))) == False{} : Bool}, nr: Gc.And({U32.is_eq(16, Rc.Rec.at(Gr.U(lk), Gr.U(n))) == False{} : Bool}, {U32.is_eq(16, Rc.Phase.at(Gr.U(lk), Gr.U(n))) == False{} : Bool})) ->
  Gc.And({St.Get(Kn.Over(Rs.One.recs(New.one(x), Gr.U(lk), Gr.U(n), a), cs), bs, 0, Rc.Rec.at(Gr.U(lk), Gr.U(n))) == Some{Given(x, a)} : Maybe<&2, U32>}, {St.Get(Kn.Over(Rs.One.recs(New.one(x), Gr.U(lk), Gr.U(n), a), cs), bs, 0, Rc.Phase.at(Gr.U(lk), Gr.U(n))) == Some{Way(x)} : Maybe<&2, U32>}):
  match x nr:
    case New.offer{_, _, _, _, +fl, +fh, _} Tuple{+n1, +n2}:
      +r = Rc.Rec.at(Gr.U(lk), Gr.U(n))
      +p = Rc.Phase.at(Gr.U(lk), Gr.U(n))
      +hp = S.Bytes(a)
      +c1 = Kn.Over(Rc.Links0(Gr.U(lk), Gr.U(n)), cs)
      +c2 = {Con{St.Store{0, r, hp}, c1} : St.Stores()}
      (under(16, U32.add(hp, 48), Kn.Over(Rc.Written(hp, fl, fh), Con{St.Store{0, p, 0}, c2}), bs, r, hp, n1, under(p, 0, c2, bs, r, hp, np, top(r, hp, c1, bs))),
        under(16, U32.add(hp, 48), Kn.Over(Rc.Written(hp, fl, fh), Con{St.Store{0, p, 0}, c2}), bs, p, 0, n2, top(p, 0, c2, bs)))
    case New.closed{_, _, _, _, _, _, _} _:
      +r = Rc.Rec.at(Gr.U(lk), Gr.U(n))
      +p = Rc.Phase.at(Gr.U(lk), Gr.U(n))
      (under(p, 4, Con{St.Store{0, r, 0}, cs}, bs, r, 0, np, top(r, 0, cs, bs)), top(p, 4, Con{St.Store{0, r, 0}, cs}, bs))

# the numbers of the links, as S.Offers.at counts them
def here(+lk: Nat, +n: Nat) -> {U32.add(Gr.U(lk), Gr.U(Rec(n))) == Link(lk, Rec(n)) : U32}:
  Equal.sym(U32, Link(lk, Rec(n)), U32.add(Gr.U(lk), Gr.U(Rec(n))), Gr.nat(lk, Rec(n)))

def there(+lk: Nat, +n: Nat) -> {U32.add(Gr.U(lk), U32.inc(Gr.U(Rec(n)))) == Link(lk, Phase(n)) : U32}:
  %Oi.u32.inc_eq(Gr.U(Rec(n))) : {U32.add(Gr.U(lk), _) == Link(lk, Phase(n)) : U32}
  %Gr.nat(Rec(n), 1n) : {U32.add(Gr.U(lk), _) == Link(lk, Phase(n)) : U32}
  %K.add.comm(1n, Rec(n)) : {U32.add(Gr.U(lk), Gr.U(_)) == Link(lk, Phase(n)) : U32}
  Equal.sym(U32, Link(lk, Phase(n)), U32.add(Gr.U(lk), Gr.U(Phase(n))), Gr.nat(lk, Phase(n)))

def next(+n: Nat) -> {U32.add(Gr.U(Rec(n)), 2) == Gr.U(Rec(1n+n)) : U32}:
  %Gr.nat(Rec(n), 2n) : {_ == Gr.U(Rec(1n+n)) : U32}
  Equal.cong(Nat, U32, m => Gr.U(m), Nat.add(Rec(n), 2n), Rec(1n+n), Li.eq([n], [], Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{2n}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Unit{}, {==}, {==}))

# one entry, with what the rest says
def con(x: New, +a: Nat, +rest: List<&2, S.Entry>, +cs: St.Stores(), +bs: Mm.Buffers, +lk: Nat, +i: U32, h: Said(cs, bs, lk, i, Given(x, a)), g: Said(cs, bs, lk, U32.inc(i), Way(x)), t: Offers(rest, cs, bs, lk, U32.add(i, 2))) -> Offers(Con{New.entry(x, a), rest}, cs, bs, lk, i):
  match x:
    case New.offer{_, _, _, _, _, _, _}:
      ((h, g), t)
    case New.closed{_, _, _, _, _, _, _}:
      ((h, g), t)

# LAW: after Record the links say the new entries, from the number n on
def offers(xs: News(), +lk: Nat, +n: Nat, +a: Nat, +cs: St.Stores(), +bs: Mm.Buffers, +h: Links(lk), +l: Gc.Le(Nat.add(n, Count(Ones(xs))), 8n)) -> Offers(Entries(xs, a), Rs.All(Ones(xs), Gr.U(lk), Gr.U(n), a, cs), bs, lk, Gr.U(Rec(n))):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +e = New.one(x)
      +es = Ones(rest)
      +k = Count(es)
      +l1 = head(n, k, l)
      +a1 = Rs.Next(e, a)
      +cs1 = Kn.Over(Rs.One.recs(e, Gr.U(lk), Gr.U(n), a), cs)
      +ds = Rs.All(es, Gr.U(lk), Gr.U(1n+n), a1, cs1)
      +w = two(x, lk, n, a, cs, bs, pr(lk, n, h, l1), reg.no(lk, n, h, l1))
      +r = Rc.Rec.at(Gr.U(lk), Gr.U(n))
      +p = Rc.Phase.at(Gr.U(lk), Gr.U(n))
      %Equal.sym(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), inc.is(n, l1)) : Offers(Con{New.entry(x, a), Entries(rest, a1)}, Rs.All(es, Gr.U(lk), _, a1, cs1), bs, lk, Gr.U(Rec(n)))
      con(x, a, Entries(rest, a1), ds, bs, lk, Gr.U(Rec(n)),
        (%Equal.sym(U32, U32.add(Gr.U(lk), Gr.U(Rec(n))), Link(lk, Rec(n)), here(lk, n)) : {St.Get(ds, bs, 0, _) == Some{Given(x, a)} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, Link(lk, Rec(n))), St.Get(cs1, bs, 0, Link(lk, Rec(n))), Some{Given(x, a)}, kept(es, lk, 1n+n, a1, cs1, bs, Rec(n), h, tail(n, k, l), Inl{Li.le([n], [], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Unit{}, {==})}),
            (%rec.is(lk, n) : {St.Get(cs1, bs, 0, _) == Some{Given(x, a)} : Maybe<&2, U32>}; K.p2.fst({St.Get(cs1, bs, 0, r) == Some{Given(x, a)} : Maybe<&2, U32>}, {St.Get(cs1, bs, 0, p) == Some{Way(x)} : Maybe<&2, U32>}, w)))),
        (%Equal.sym(U32, U32.add(Gr.U(lk), U32.inc(Gr.U(Rec(n)))), Link(lk, Phase(n)), there(lk, n)) : {St.Get(ds, bs, 0, _) == Some{Way(x)} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, Link(lk, Phase(n))), St.Get(cs1, bs, 0, Link(lk, Phase(n))), Some{Way(x)}, kept(es, lk, 1n+n, a1, cs1, bs, Phase(n), h, tail(n, k, l), Inl{Li.le([n], [], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Unit{}, {==})}),
            (%phase.is(lk, n) : {St.Get(cs1, bs, 0, _) == Some{Way(x)} : Maybe<&2, U32>}; K.p2.snd({St.Get(cs1, bs, 0, r) == Some{Given(x, a)} : Maybe<&2, U32>}, {St.Get(cs1, bs, 0, p) == Some{Way(x)} : Maybe<&2, U32>}, w)))),
        (%Equal.sym(U32, U32.add(Gr.U(Rec(n)), 2), Gr.U(Rec(1n+n)), next(n)) : Offers(Entries(rest, a1), ds, bs, lk, _); offers(rest, lk, 1n+n, a1, cs1, bs, h, tail(n, k, l))))
