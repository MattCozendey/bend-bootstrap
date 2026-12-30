# selection: the byte that is read in a value
# ===========================================
#
# Flow reads a byte in the term of a value (Program.unword), and Rt.byte reads it in the value,
# constructor by constructor (done_read.bend: Read). Both read the same.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vb
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proofs/view.bend as Vf
import ../impl.bend as Sl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./ctor_open.bend as Co

# Terms
# -----

def Unit.is(+k: List<&2, Word(8n)>) -> Bool:
  Sd.Name.is_eq(k, Pg.Program.name.unit())

# b, when the label u is ()
def Bit.end(ok: Bool, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match ok:
    case True{}: b
    case False{}: None{}

# the bit that a term is
def Term.bit(t: Bk.Term) -> Maybe<&2, Bool>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+c}, Bk.Term.Lab{+u}}:
      Bit.end(Unit.is(u), Pg.Program.unbit(c))
    case _:
      None{}

# a word with the bit b and the rest w, where the pairs of the name k end with the label u
def Word.end(+p: Nat, +k: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, b: Maybe<&2, Bool>, w: Maybe<&2, Word(p)>) -> Maybe<&2, Word(1n+p)>:
  Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Unit.is(u), b, w)

def con.nobit(+p: Nat, ok: Bool, w: Maybe<&2, Word(p)>) -> {None{} == Pg.Program.unword.con(p, ok, None{}, w) : Maybe<&2, Word(1n+p)>}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def con.no(+p: Nat, b: Maybe<&2, Bool>, w: Maybe<&2, Word(p)>) -> {None{} == Pg.Program.unword.con(p, False{}, b, w) : Maybe<&2, Word(1n+p)>}:
  {==}

# the test of the bit's own end moves to the bit
def con.end(+p: Nat, k: Bool, u1: Bool, u2: Bool, +b: Maybe<&2, Bool>, +w: Maybe<&2, Word(p)>) -> {Pg.Program.unword.con(p, k && u1 && u2, b, w) == Pg.Program.unword.con(p, k && u2, Bit.end(u1, b), w) : Maybe<&2, Word(1n+p)>}:
  match k u1 u2:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

# the pairs t of the name k: two fields
def Term.con(+p: Nat, +k: List<&2, Word(8n)>, t: Bk.Term) -> Maybe<&2, Word(1n+p)>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{+u}}}:
      Word.end(p, k, u, Term.bit(b), Pg.Program.unword(p, w))
    case _:
      None{}

type PairM<A: Data> is Data:
  PairM{lhs: Maybe<&2, A>, rhs: Maybe<&2, A>}

def PairM.eq(-A: Data, r: PairM<A>) -> Type:
  match r:
    case PairM{l, rhs}: {l == rhs : Maybe<&2, A>}

type StepB<p: Nat> is Data:
  StepB{lhs: Maybe<&2, Word(1n+p)>, bit: Maybe<&2, Bool>}

def StepB.eq(+p: Nat, +k: List<&2, Word(8n)>, +b: Bk.Term, +t: Bk.Term, sb: StepB<p>) -> Type:
  match sb:
    case StepB{lhs, bit}:
      {bit == Term.bit(b) : Maybe<&2, Bool>} -> {lhs == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}) : Maybe<&2, Word(1n+p)>}

# case by case in the order of the pattern of Program.unword
def bit.last(e: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w: Bk.Term) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, e}}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, e}}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(13n, PairM<Word(1n+p)>, e,
    u => PairM{Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, u}}}), Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, u}})},
    _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
    u2 => con.end(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Unit.is(u1), Unit.is(u2), Pg.Program.unbit(c), Pg.Program.unword(p, w)))

def bit.rest.q(q: Bk.Quan, +w: Bk.Term, +e: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q, w, e}}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, Bk.Term.Tup{q, w, e}}) : Maybe<&2, Word(1n+p)>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: bit.last(e, p, k, c, u1, w)
    case Bk.Quan.Q2{}: {==}

def bit.rest(t: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>) ->
  {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, t}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(10n, PairM<Word(1n+p)>, t,
    u => PairM{Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, u}}), Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, Bk.Term.Lab{u1}}, u})},
    _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
    q => w => e => bit.rest.q(q, w, e, p, k, c, u1))

# with no bit there is no word
def nobit.last(e: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +b: Bk.Term, +w: Bk.Term, +no: {Term.bit(b) == None{} : Maybe<&2, Bool>}) -> {None{} == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, w, e}}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(13n, Maybe<&2, Word(1n+p)>, e,
    u => Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, w, u}}),
    _ => None{}, _ => r => {None{} == r : Maybe<&2, Word(1n+p)>}, _ => {==}, {==},
    u2 => (%Equal.sym(Maybe<&2, Bool>, Term.bit(b), None{}, no) : {None{} == Word.end(p, k, u2, _, Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}; con.nobit(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Unit.is(u2), Pg.Program.unword(p, w))))

def nobit.rest.q(q: Bk.Quan, +w: Bk.Term, +e: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +b: Bk.Term, +no: {Term.bit(b) == None{} : Maybe<&2, Bool>}) -> {None{} == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{q, w, e}}) : Maybe<&2, Word(1n+p)>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: nobit.last(e, p, k, b, w, no)
    case Bk.Quan.Q2{}: {==}

def nobit.rest(t: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +b: Bk.Term, +no: {Term.bit(b) == None{} : Maybe<&2, Bool>}) -> {None{} == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(10n, Maybe<&2, Word(1n+p)>, t,
    u => Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, u}),
    _ => None{}, _ => r => {None{} == r : Maybe<&2, Word(1n+p)>}, _ => {==}, {==},
    q => w => e => nobit.rest.q(q, w, e, p, k, b, no))

def bit.two(b2: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +t: Bk.Term) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, t}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(13n, StepB<p>, b2,
    u => StepB{Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, u}, t}}), Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, u})},
    _ => StepB{None{}, None{}},
    u => sb => StepB.eq(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, u}, t, sb),
    u => eb => nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, u}, Equal.sym(Maybe<&2, Bool>, None{}, Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, u}), eb)), {==},
    u1 => _ => bit.rest(t, p, k, c, u1))({==})

def bit.one(b1: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +b2: Bk.Term, +t: Bk.Term) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, t}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(13n, StepB<p>, b1,
    u => StepB{Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, u, b2}, t}}), Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, u, b2})},
    _ => StepB{None{}, None{}},
    u => sb => StepB.eq(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, u, b2}, t, sb),
    u => eb => nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, u, b2}, Equal.sym(Maybe<&2, Bool>, None{}, Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, u, b2}), eb)), {==},
    c => _ => bit.two(b2, p, k, c, t))({==})

def bit.any.q(q: Bk.Quan, +b1: Bk.Term, +b2: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +t: Bk.Term) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{q, b1, b2}, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{q, b1, b2}, t}) : Maybe<&2, Word(1n+p)>}:
  match q:
    case Bk.Quan.Q0{}: nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q0{}, b1, b2}, {==})
    case Bk.Quan.Q1{}: bit.one(b1, p, k, b2, t)
    case Bk.Quan.Q2{}: nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q2{}, b1, b2}, {==})

def bit.any(b: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +t: Bk.Term) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(10n, StepB<p>, b,
    u => StepB{Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, u, t}}), Term.bit(u)},
    _ => StepB{None{}, None{}},
    u => sb => StepB.eq(p, k, u, t, sb),
    u => eb => nobit.rest(t, p, k, u, Equal.sym(Maybe<&2, Bool>, None{}, Term.bit(u), eb)), {==},
    q => b1 => b2 => _ => bit.any.q(q, b1, b2, p, k, t))({==})

def term.con.q(q: Bk.Quan, +b: Bk.Term, +t2: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{q, b, t2}}) == Term.con(p, k, Bk.Term.Tup{q, b, t2}) : Maybe<&2, Word(1n+p)>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: bit.any(b, p, k, t2)
    case Bk.Quan.Q2{}: {==}

# LEMMA: a word of 1 + p bits in the pairs t of the name k
def term.con(t: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t}) == Term.con(p, k, t) : Maybe<&2, Word(1n+p)>}:
  Vb.term.at.f(10n, PairM<Word(1n+p)>, t,
    u => PairM{Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, u}), Term.con(p, k, u)},
    _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
    q => b => t2 => term.con.q(q, b, t2, p, k))

# Readings of a constructor
# -------------------------

# no bits, one bit, and 1 + p bits, in the constructor c that is read
def Zero.of(+c: Maybe<&2, Fl.View>) -> Maybe<&2, Word(0n)>:
  Pg.Program.unword.nil(Co.Is.exact(c, Pg.Program.name.wnil(), 0n))

def Bit.of(+c: Maybe<&2, Fl.View>) -> Maybe<&2, Bool>:
  Pg.Program.unbit.if(Co.Is.exact(c, Nt.Name.bool(True{}), 0n), Co.Is.exact(c, Nt.Name.bool(False{}), 0n))

def Step.of(+p: Nat, c: Maybe<&2, Fl.View>) -> Maybe<&2, Word(1n+p)>:
  match c:
    case Some{Fl.View{+k, Fl.Val.con{+b, Fl.Val.con{+r, Fl.Val.nil{}}}}}:
      Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))
    case _:
      None{}

# A bit
# -----

def name.none(+k: List<&2, Word(8n)>, +a: Fl.Val, +vs: Fl.Val) -> {None{} == Bit.of(Some{Fl.View{k, Fl.Val.con{a, vs}}}) : Maybe<&2, Bool>}:
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.bool(True{})), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Nt.Name.bool(True{})))) : {None{} == Pg.Program.unbit.if(_, Bool.and(Sd.Name.is_eq(k, Nt.Name.bool(False{})), False{})) : Maybe<&2, Bool>}
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.bool(False{})), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Nt.Name.bool(False{})))) : {None{} == Pg.Program.unbit.if(False{}, _) : Maybe<&2, Bool>}
  {==}

def name.bit(+k: List<&2, Word(8n)>) -> {Pg.Program.unbit(k) == Bit.of(Some{Fl.View{k, Fl.Val.nil{}}}) : Maybe<&2, Bool>}:
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.bool(True{})), True{}), Sd.Name.is_eq(k, Nt.Name.bool(True{})), K.and.t(Sd.Name.is_eq(k, Nt.Name.bool(True{})))) : {Pg.Program.unbit(k) == Pg.Program.unbit.if(_, Bool.and(Sd.Name.is_eq(k, Nt.Name.bool(False{})), True{})) : Maybe<&2, Bool>}
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Nt.Name.bool(False{})), True{}), Sd.Name.is_eq(k, Nt.Name.bool(False{})), K.and.t(Sd.Name.is_eq(k, Nt.Name.bool(False{})))) : {Pg.Program.unbit(k) == Pg.Program.unbit.if(Sd.Name.is_eq(k, Nt.Name.bool(True{})), _) : Maybe<&2, Bool>}
  {==}

# the pairs of the name k whose first field is a0
def bit.map(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +a: Fl.Val) -> {None{} == Bit.of(Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, F))) : Maybe<&2, Bool>}:
  match F:
    case Some{+vs}: name.none(k, a, vs)
    case None{}: {==}

def bit.ctor(e: Bool, +k: List<&2, Word(8n)>, +a: Fl.Val, +vs: Fl.Val) -> {None{} == Bit.of(Dr.Pairs(k, Fl.Fields.ctor(e, Fl.Val.con{a, vs}))) : Maybe<&2, Bool>}:
  match e:
    case True{}: name.none(k, a, vs)
    case False{}: {==}

def bit.lab(e: Bool, +k: List<&2, Word(8n)>) -> {Bit.end(e, Pg.Program.unbit(k)) == Bit.of(Dr.Pairs(k, Fl.Fields.end(e))) : Maybe<&2, Bool>}:
  match e:
    case True{}: name.bit(k)
    case False{}: {==}

def bit.view(m: Maybe<&2, Fl.View>, +k: List<&2, Word(8n)>) -> {None{} == Bit.of(Dr.Pairs(k, Ds.Fields.open(m, 15n))) : Maybe<&2, Bool>}:
  match m:
    case Some{Fl.View{+j0, +ws0}}:
      %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j0, ws0}}), Nat.is_lt(Fl.Val.length(ws0), 15n), Fl.Val.con{Fl.Val.lab{j0}, ws0}) : {None{} == Bit.of(Dr.Pairs(k, _)) : Maybe<&2, Bool>}
      bit.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j0, ws0}})), Nat.is_lt(Fl.Val.length(ws0), 15n)), k, Fl.Val.lab{j0}, ws0)
    case None{}: {==}

# Shared Fl.Val eliminator for term/read equalities (9 dead arms -> one {==})
def val.dead.def(-A: Data) -> Fl.Val -> PairM<A>:
  \{Fl.Val.lab: +k => PairM{None{}, None{}};
  \{Fl.Val.rfl: PairM{None{}, None{}};
  \{Fl.Val.opq: PairM{None{}, None{}};
  \{Fl.Val.tup: \{Bk.Quan.Q0: +a => +b => PairM{None{}, None{}};
    \{Bk.Quan.Q1: +a => +b => PairM{None{}, None{}};
    \{Bk.Quan.Q2: +a => +b => PairM{None{}, None{}}; \{}}}};
  \{Fl.Val.ctor: +k => +ws => PairM{None{}, None{}};
  \{Fl.Val.nat: +n => PairM{None{}, None{}};
  \{Fl.Val.u32: +w => PairM{None{}, None{}};
  \{Fl.Val.word: +n => +w => PairM{None{}, None{}};
  \{Fl.Val.odd: +k => PairM{None{}, None{}};
  \{Fl.Val.fun: +fn => +vs => PairM{None{}, None{}};
  \{Fl.Val.exp: +fn => +vs => PairM{None{}, None{}};
  \{Fl.Val.nil: PairM{None{}, None{}};
  \{Fl.Val.con: +a => +b => PairM{None{}, None{}}; \{}}}}}}}}}}}}}}

def val.dead.mask(-A: Data, f: Fl.Val -> PairM<A>) -> Fl.Val -> PairM<A>:
  \{Fl.Val.lab: +k => PairM{None{}, None{}};
  \{Fl.Val.rfl: f(Fl.Val.rfl{});
  \{Fl.Val.opq: f(Fl.Val.opq{});
  \{Fl.Val.tup: \{Bk.Quan.Q0: +a => +b => f(Fl.Val.tup{Bk.Quan.Q0{}, a, b});
    \{Bk.Quan.Q1: +a => +b => PairM{None{}, None{}};
    \{Bk.Quan.Q2: +a => +b => f(Fl.Val.tup{Bk.Quan.Q2{}, a, b}); \{}}}};
  \{Fl.Val.ctor: +k => +ws => PairM{None{}, None{}};
  \{Fl.Val.nat: +n => PairM{None{}, None{}};
  \{Fl.Val.u32: +w => PairM{None{}, None{}};
  \{Fl.Val.word: +n => +w => PairM{None{}, None{}};
  \{Fl.Val.odd: +k => f(Fl.Val.odd{k});
  \{Fl.Val.fun: +fn => +vs => f(Fl.Val.fun{fn, vs});
  \{Fl.Val.exp: +fn => +vs => f(Fl.Val.exp{fn, vs});
  \{Fl.Val.nil: f(Fl.Val.nil{});
  \{Fl.Val.con: +a => +b => f(Fl.Val.con{a, b}); \{}}}}}}}}}}}}}}

def val.dead.eq(-A: Data, -v: Fl.Val, -f: Fl.Val -> PairM<A>,
  e: {val.dead.mask(A, f) == val.dead.def(A) : Fl.Val -> PairM<A>},
  ef: {val.dead.mask(A, f)(v) == f(v) : PairM<A>},
  ed: {val.dead.def(A)(v) == PairM{None{}, None{}} : PairM<A>}) -> PairM.eq(A, f(v)):
  eq1 = Equal.trans(PairM<A>, f(v), val.dead.mask(A, f)(v), PairM{None{}, None{}},
    Equal.sym(PairM<A>, val.dead.mask(A, f)(v), f(v), ef),
    Equal.trans(PairM<A>, val.dead.mask(A, f)(v), val.dead.def(A)(v), PairM{None{}, None{}},
      Equal.cong(Fl.Val -> PairM<A>, PairM<A>, g => g(v), val.dead.mask(A, f), val.dead.def(A), e), ed))
  %Equal.sym(PairM<A>, f(v), PairM{None{}, None{}}, eq1) : PairM.eq(A, _)
  {==}

def val.read.elim(-A: Data, v: Fl.Val, -f: Fl.Val -> PairM<A>,
  e: {val.dead.mask(A, f) == val.dead.def(A) : Fl.Val -> PairM<A>},
  hlab: @+k: List<&2, Word(8n)> -> PairM.eq(A, f(Fl.Val.lab{k})),
  htup: @+a: Fl.Val -> @+b: Fl.Val -> {v == Fl.Val.tup{Bk.Quan.Q1{}, a, b} : Fl.Val} -> PairM.eq(A, f(Fl.Val.tup{Bk.Quan.Q1{}, a, b})),
  hctor: @+k: List<&2, Word(8n)> -> @+ws: Fl.Val -> {v == Fl.Val.ctor{k, ws} : Fl.Val} -> PairM.eq(A, f(Fl.Val.ctor{k, ws})),
  hnat0: PairM.eq(A, f(Fl.Val.nat{0n})),
  hnatS: @+n: Nat -> PairM.eq(A, f(Fl.Val.nat{1n+n})),
  hu32: @+w: Word(32n) -> PairM.eq(A, f(Fl.Val.u32{U32{w}})),
  hword0: @+w: Word(0n) -> PairM.eq(A, f(Fl.Val.word{0n, w})),
  hwordS: @+n: Nat -> @+c: Bool -> @+w: Word(n) -> PairM.eq(A, f(Fl.Val.word{1n+n, WCon{c, w}}))) -> PairM.eq(A, f(v)):
  match v htup hctor:
    case Fl.Val.lab{+k0} _ _: hlab(k0)
    case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0} ht _: ht(a0, b0, {==})
    case Fl.Val.ctor{+j0, +ws0} _ hc: hc(j0, ws0, {==})
    case Fl.Val.nat{0n} _ _: hnat0
    case Fl.Val.nat{1n+(+n0)} _ _: hnatS(n0)
    case Fl.Val.u32{U32{+w0}} _ _: hu32(w0)
    case Fl.Val.word{0n, +w0} _ _: hword0(w0)
    case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}} _ _: hwordS(n0, c0, w0)
    case Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0} _ _: val.dead.eq(A, Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, f, e, {==}, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0} _ _: val.dead.eq(A, Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, f, e, {==}, {==})
    case Fl.Val.rfl{} _ _: val.dead.eq(A, Fl.Val.rfl{}, f, e, {==}, {==})
    case Fl.Val.opq{} _ _: val.dead.eq(A, Fl.Val.opq{}, f, e, {==}, {==})
    case Fl.Val.odd{+k0} _ _: val.dead.eq(A, Fl.Val.odd{k0}, f, e, {==}, {==})
    case Fl.Val.fun{+fn0, +vs0} _ _: val.dead.eq(A, Fl.Val.fun{fn0, vs0}, f, e, {==}, {==})
    case Fl.Val.exp{+fn0, +vs0} _ _: val.dead.eq(A, Fl.Val.exp{fn0, vs0}, f, e, {==}, {==})
    case Fl.Val.nil{} _ _: val.dead.eq(A, Fl.Val.nil{}, f, e, {==}, {==})
    case Fl.Val.con{+a0, +b0} _ _: val.dead.eq(A, Fl.Val.con{a0, b0}, f, e, {==}, {==})

def bit.pairs(b: Fl.Val, +k: List<&2, Word(8n)>) -> {Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(b, False{})}) == Bit.of(Dr.Pairs(k, Ds.Strict.fields(15n, b))) : Maybe<&2, Bool>}:
  val.read.elim(Bool, b, u => PairM{Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(u, False{})}), Bit.of(Dr.Pairs(k, Ds.Strict.fields(15n, u)))}, {==},
    +k0 => bit.lab(Unit.is(k0), k),
    +a0 => +b0 => _ => bit.map(Ds.Strict.fields(14n, b0), k, a0),
    +j0 => +ws0 => _ => bit.view(Some{Fl.View{j0, ws0}}, k),
    name.none(k, Fl.Val.lab{Nt.Name.zero()}, Fl.Val.nil{}),
    +n0 => name.none(k, Fl.Val.lab{Nt.Name.succ()}, Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}}),
    +w0 => name.none(k, Fl.Val.lab{Nt.Name.u32()}, Fl.Val.con{Fl.Val.word{32n, w0}, Fl.Val.nil{}}),
    +_ => name.none(k, Fl.Val.lab{Pg.Program.name.wnil()}, Fl.Val.nil{}),
    +n0 => +c0 => +w0 => name.none(k, Fl.Val.lab{Pg.Program.name.wcon()}, Fl.Val.con{Fl.Val.bool(c0), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}}))

def bit.own(vs: Fl.Val, +k: List<&2, Word(8n)>, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}:
  Vf.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.fields{}), u => {Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(u, True{})}) == Bit.of(Some{Fl.View{k, u}}) : Maybe<&2, Bool>}, good, {==},
    _ => name.bit(k),
    a0 => b0 => _ => name.none(k, a0, b0))

def bit.tup(a: Fl.Val, +b: Fl.Val) -> {Term.bit(Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, False{})) == Bit.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, Bool>}:
  val.read.elim(Bool, a, u => PairM{Term.bit(Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, u, b}, False{})), Bit.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, u, b}))}, {==},
    +k0 => bit.pairs(b, k0), +_ => +_ => _ => {==}, +_ => +_ => _ => {==}, {==}, +_ => {==}, +_ => {==}, +_ => {==}, +_ => +_ => +_ => {==})

# LEMMA: the bit that a value is
def bit.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Term.bit(Fs.Val.term(v, False{})) == Bit.of(Dr.Read(v)) : Maybe<&2, Bool>}:
  val.read.elim(Bool, v, u => PairM{Term.bit(Fs.Val.term(u, False{})), Bit.of(Dr.Read(u))}, {==},
    +_ => {==}, +a0 => +b0 => _ => bit.tup(a0, b0),
    +j0 => +ws0 => eq => bit.own(ws0, j0, K.and.r(Nat.is_lt(Fl.Val.length(ws0), 16n), Re.Val.is_good(ws0, Re.Place.fields{}), (%eq : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good))),
    {==}, +_ => {==}, +_ => {==}, +_ => {==}, +_ => +_ => +_ => {==})

# No bits
# -------

def zero.none(+k: List<&2, Word(8n)>, +a: Fl.Val, +vs: Fl.Val) -> {None{} == Zero.of(Some{Fl.View{k, Fl.Val.con{a, vs}}}) : Maybe<&2, Word(0n)>}:
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wnil()))) : {None{} == Pg.Program.unword.nil(_) : Maybe<&2, Word(0n)>}
  {==}

def zero.map(F: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +a: Fl.Val) -> {None{} == Zero.of(Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, F))) : Maybe<&2, Word(0n)>}:
  match F:
    case Some{+vs}: zero.none(k, a, vs)
    case None{}: {==}

def zero.ctor(e: Bool, +k: List<&2, Word(8n)>, +a: Fl.Val, +vs: Fl.Val) -> {None{} == Zero.of(Dr.Pairs(k, Fl.Fields.ctor(e, Fl.Val.con{a, vs}))) : Maybe<&2, Word(0n)>}:
  match e:
    case True{}: zero.none(k, a, vs)
    case False{}: {==}

def zero.lab(e: Bool, +k: List<&2, Word(8n)>) -> {Pg.Program.unword.nil(Sd.Name.is_eq(k, Pg.Program.name.wnil()) && e) == Zero.of(Dr.Pairs(k, Fl.Fields.end(e))) : Maybe<&2, Word(0n)>}:
  match e:
    case True{}: {==}
    case False{}:
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wnil()))) : {Pg.Program.unword.nil(_) == Zero.of(Dr.Pairs(k, Fl.Fields.end(False{}))) : Maybe<&2, Word(0n)>}
      {==}

def zero.pairs(b: Fl.Val, +k: List<&2, Word(8n)>) -> {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(b, False{})}) == Zero.of(Dr.Pairs(k, Ds.Strict.fields(15n, b))) : Maybe<&2, Word(0n)>}:
  val.read.elim(Word(0n), b, u => PairM{Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(u, False{})}), Zero.of(Dr.Pairs(k, Ds.Strict.fields(15n, u)))}, {==},
    +k0 => zero.lab(Unit.is(k0), k),
    +a0 => +b0 => _ => zero.map(Ds.Strict.fields(14n, b0), k, a0),
    +j0 => +ws0 => _ =>
      (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j0, ws0}}), Nat.is_lt(Fl.Val.length(ws0), 15n), Fl.Val.con{Fl.Val.lab{j0}, ws0}) : {None{} == Zero.of(Dr.Pairs(k, _)) : Maybe<&2, Word(0n)>};
      zero.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j0, ws0}})), Nat.is_lt(Fl.Val.length(ws0), 15n)), k, Fl.Val.lab{j0}, ws0)),
    zero.none(k, Fl.Val.lab{Nt.Name.zero()}, Fl.Val.nil{}),
    +n0 => zero.none(k, Fl.Val.lab{Nt.Name.succ()}, Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}}),
    +w0 => zero.none(k, Fl.Val.lab{Nt.Name.u32()}, Fl.Val.con{Fl.Val.word{32n, w0}, Fl.Val.nil{}}),
    +_ => zero.none(k, Fl.Val.lab{Pg.Program.name.wnil()}, Fl.Val.nil{}),
    +n0 => +c0 => +w0 => zero.none(k, Fl.Val.lab{Pg.Program.name.wcon()}, Fl.Val.con{Fl.Val.bool(c0), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}}))

def zero.own(vs: Fl.Val, +k: List<&2, Word(8n)>, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}:
  Vf.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.fields{}), u => {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(u, True{})}) == Zero.of(Some{Fl.View{k, u}}) : Maybe<&2, Word(0n)>}, good, {==},
    _ => {==},
    a0 => b0 => _ => zero.none(k, a0, b0))

def zero.tup(a: Fl.Val, +b: Fl.Val) -> {Pg.Program.unword(0n, Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, False{})) == Zero.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, Word(0n)>}:
  val.read.elim(Word(0n), a, u => PairM{Pg.Program.unword(0n, Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, u, b}, False{})), Zero.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, u, b}))}, {==},
    +k0 => zero.pairs(b, k0), +_ => +_ => _ => {==}, +_ => +_ => _ => {==}, {==}, +_ => {==}, +_ => {==}, +_ => {==}, +_ => +_ => +_ => {==})

# LEMMA: the word of no bits that a value is
def zero.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Pg.Program.unword(0n, Fs.Val.term(v, False{})) == Zero.of(Dr.Read(v)) : Maybe<&2, Word(0n)>}:
  val.read.elim(Word(0n), v, u => PairM{Pg.Program.unword(0n, Fs.Val.term(u, False{})), Zero.of(Dr.Read(u))}, {==},
    +_ => {==}, +a0 => +b0 => _ => zero.tup(a0, b0),
    +j0 => +ws0 => eq => zero.own(ws0, j0, K.and.r(Nat.is_lt(Fl.Val.length(ws0), 16n), Re.Val.is_good(ws0, Re.Place.fields{}), (%eq : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good))),
    {==}, +_ => {==}, +_ => {==}, +_ => {==}, +_ => +_ => +_ => {==})

# One bit and more
# ----------------

# the pairs of k end after the fields x and r; e says with the label ()
def step.end(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && e, Term.bit(Fs.Val.term(x, False{})), Pg.Program.unword(p, Fs.Val.term(r, False{}))) ==
    Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, Fl.Fields.end(e))))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}:
      +w = Pg.Program.unword(p, Fs.Val.term(r, False{}))
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), True{}), Sd.Name.is_eq(k, Pg.Program.name.wcon()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wcon()))) : {Pg.Program.unword.con(p, _, Term.bit(Fs.Val.term(x, False{})), w) == Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Bit.of(Dr.Read(x)), w) : Maybe<&2, Word(1n+p)>}
      %bit.read(x, gx) : {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Term.bit(Fs.Val.term(x, False{})), w) == Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), _, w) : Maybe<&2, Word(1n+p)>}
      {==}
    case False{}:
      +w = Pg.Program.unword(p, Fs.Val.term(r, False{}))
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon()))) : {Pg.Program.unword.con(p, _, Term.bit(Fs.Val.term(x, False{})), w) == None{} : Maybe<&2, Word(1n+p)>}
      Equal.sym(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword.con(p, False{}, Term.bit(Fs.Val.term(x, False{})), w), con.no(p, Term.bit(Fs.Val.term(x, False{})), w))

# three fields and more
def step.more(F: Maybe<&2, Fl.Val>, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +z: Fl.Val) ->
  {None{} == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{z, vs}, F))))) : Maybe<&2, Word(1n+p)>}:
  match F:
    case Some{_}: {==}
    case None{}: {==}

def step.more.ctor(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +j: List<&2, Word(8n)>, +ws: Fl.Val) ->
  {None{} == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, ws}))))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}: {==}
    case False{}: {==}

# after two fields
def step.two(z: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(r, False{}), Fs.Val.term(z, False{})}}) ==
    Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, Ds.Strict.fields(13n, z))))) : Maybe<&2, Word(1n+p)>}:
  val.read.elim(Word(1n+p), z, u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(r, False{}), Fs.Val.term(u, False{})}}), Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, Ds.Strict.fields(13n, u)))))}, {==},
    +k0 => step.end(Unit.is(k0), p, k, x, r, gx),
    +a0 => +b0 => _ => step.more(Ds.Strict.fields(12n, b0), p, k, x, r, a0),
    +j0 => +ws0 => _ =>
      (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j0, ws0}}), Nat.is_lt(Fl.Val.length(ws0), 13n), Fl.Val.con{Fl.Val.lab{j0}, ws0}) : {None{} == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, _)))) : Maybe<&2, Word(1n+p)>};
      step.more.ctor(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j0, ws0}})), Nat.is_lt(Fl.Val.length(ws0), 13n)), p, k, x, r, j0, ws0)),
    {==}, +_ => {==}, +_ => {==}, +_ => {==}, +_ => +_ => +_ => {==})

def step.one.lab(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val) -> {None{} == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.end(e)))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}: {==}
    case False{}: {==}

def step.one.con(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, +y: Fl.Val, +ws: Fl.Val) ->
  {None{} == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}})))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}: {==}
    case False{}: {==}

# a constructor of the name j after one field
def step.one.ctor(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +j: List<&2, Word(8n)>, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}}) ==
    Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, ws}}, 14n)))) : Maybe<&2, Word(1n+p)>}:
  Vf.val.at.f2(11n, 12n, PairM<Word(1n+p)>, ws,
    u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(u, True{})}}), Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Fields.open(Some{Fl.View{j, u}}, 14n))))},
    _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
    step.end(True{}, p, k, x, Fl.Val.lab{j}, gx),
    a0 => b0 =>
      (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{a0, b0}}}), Nat.is_lt(1n+Fl.Val.length(b0), 14n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{a0, b0}}) : {None{} == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, _))) : Maybe<&2, Word(1n+p)>};
      step.one.con(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j, Fl.Val.con{a0, b0}}})), Nat.is_lt(1n+Fl.Val.length(b0), 14n)), p, k, x, j, a0, b0)))

# after one field
def step.one(y: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(y, False{})}) == Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, y)))) : Maybe<&2, Word(1n+p)>}:
  val.read.elim(Word(1n+p), y, u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(u, False{})}), Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Ds.Strict.fields(14n, u))))}, {==},
    +k0 => step.one.lab(Unit.is(k0), p, k, x),
    +a0 => +b0 => _ => step.two(b0, p, k, x, a0, gx),
    +j0 => +ws0 => _ => step.one.ctor(ws0, p, k, x, j0, gx),
    step.end(True{}, p, k, x, Fl.Val.lab{Nt.Name.zero()}, gx),
    +_ => {==}, +_ => {==},
    +_ => step.end(True{}, p, k, x, Fl.Val.lab{Pg.Program.name.wnil()}, gx),
    +_ => +_ => +_ => {==})

# a label in the place of the bit
def step.lab(+p: Nat, ok: Bool, k: Bool, +w: Maybe<&2, Word(p)>) -> {Pg.Program.unword.con(p, ok, None{}, w) == Pg.Program.unword.con(p, k, None{}, w) : Maybe<&2, Word(1n+p)>}:
  Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword.con(p, ok, None{}, w), None{}, Pg.Program.unword.con(p, k, None{}, w), Equal.sym(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword.con(p, ok, None{}, w), con.nobit(p, ok, w)), con.nobit(p, k, w))

def step.none(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, +z: Fl.Val, +ws: Fl.Val) ->
  {None{} == Step.of(p, Dr.Pairs(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.con{z, ws}}}))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}: {==}
    case False{}: {==}

# a constructor of one field right after the label; b: it is a leaf of an array
def con.leaf(b: Bool, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, ws: Fl.Val, h: {Dr.Is.last(ws) == True{} : Bool}) ->
  {None{} == Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}})))) : Maybe<&2, Word(1n+p)>}:
  match b:
    case True{}: {==}
    case False{}:
      Vf.val.at.f(11n, Maybe<&2, Word(1n+p)>, ws,
        u => Step.of(p, Dr.Pairs(k, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}}))),
        _ => None{}, u => r => {Dr.Is.last(u) == True{} : Bool} -> {None{} == r : Maybe<&2, Word(1n+p)>},
        _ => _ => {==}, {==},
        f => K.ff({None{} == Step.of(p, Dr.Pairs(k, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.nil{}}}))) : Maybe<&2, Word(1n+p)>}, f))(h)

def con.last(b: Bool, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, None{}, Pg.Program.unword(p, Fs.Val.term(y, False{}))) == Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, Fl.Val.nil{}}})))) : Maybe<&2, Word(1n+p)>}:
  match b:
    case True{}:
      Equal.sym(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, None{}, Pg.Program.unword(p, Fs.Val.term(y, False{}))), con.nobit(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, Pg.Program.unword(p, Fs.Val.term(y, False{}))))
    case False{}:
      step.lab(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Pg.Program.unword(p, Fs.Val.term(y, False{})))

def step.ctor.con.if(b: Bool, ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(ws, True{})}}) == Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(ws)) && b, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(ws), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}})))) : Maybe<&2, Word(1n+p)>}:
  match b:
    case True{}:
      Vf.val.at.f2(11n, 12n, PairM<Word(1n+p)>, ws,
        u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(u, True{})}}), Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(u)) && True{}, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(u), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}}))))},
        _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
        con.last(True{}, p, k, j, y),
        a0 => b0 => step.none(Nat.is_lt(2n+Fl.Val.length(b0), 15n), p, k, j, y, a0, b0))
    case False{}:
      Vf.val.at.f2(11n, 12n, PairM<Word(1n+p)>, ws,
        u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(u, True{})}}), Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, Nat.is_eq(0n, Fl.Val.length(u)) && False{}, None{}, Fl.Fields.ctor(Nat.is_lt(1n+Fl.Val.length(u), 15n), Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, u}}))))},
        _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
        con.last(False{}, p, k, j, y),
        a0 => b0 => step.none(Nat.is_lt(2n+Fl.Val.length(b0), 15n), p, k, j, y, a0, b0))

def step.ctor.con(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(y, False{}), Fs.Val.term(ws, True{})}}) == Step.of(p, Dr.Pairs(k, Ds.Fields.open(Some{Fl.View{j, Fl.Val.con{y, ws}}}, 15n))) : Maybe<&2, Word(1n+p)>}:
  step.ctor.con.if(Sd.Name.is_eq(j, Sl.Name.leaf()), ws, p, k, j, y)

# a constructor of the name j right after the label k
def step.ctor(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) -> {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}) == Step.of(p, Dr.Pairs(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n))) : Maybe<&2, Word(1n+p)>}:
  Vf.val.at.f(12n, PairM<Word(1n+p)>, ws,
    u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(u, True{})}), Step.of(p, Dr.Pairs(k, Ds.Fields.open(Some{Fl.View{j, u}}, 15n)))},
    _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
    a0 => b0 => step.ctor.con(b0, p, k, j, a0))

def step.zero.lab(e: Bool, +p: Nat, +k: List<&2, Word(8n)>) -> {None{} == Step.of(p, Dr.Pairs(k, Fl.Fields.end(e))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}: {==}
    case False{}: {==}

def step.pairs(b: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Term.con(p, k, Fs.Val.term(b, False{})) == Step.of(p, Dr.Pairs(k, Ds.Strict.fields(15n, b))) : Maybe<&2, Word(1n+p)>}:
  val.read.elim(Word(1n+p), b, u => PairM{Term.con(p, k, Fs.Val.term(u, False{})), Step.of(p, Dr.Pairs(k, Ds.Strict.fields(15n, u)))}, {==},
    +k0 => step.zero.lab(Unit.is(k0), p, k),
    +a0 => +b0 => eq => step.one(b0, p, k, a0, Rf.tup.ga(a0, b0, (%eq : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good))),
    +j0 => +ws0 => _ => step.ctor(ws0, p, k, j0),
    {==},
    +n0 => step.lab(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Pg.Program.unword(p, Fs.Val.term(Fl.Val.nat{n0}, False{}))),
    +w0 => step.lab(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Pg.Program.unword(p, Fs.Val.term(Fl.Val.word{32n, w0}, False{}))),
    +_ => {==}, +_ => +_ => +_ => {==})

# two fields of a constructor k
def step.own.two(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(r, False{}), Fs.Val.term(ws, True{})}}) == Step.of(p, Some{Fl.View{k, Fl.Val.con{x, Fl.Val.con{r, ws}}}}) : Maybe<&2, Word(1n+p)>}:
  Vf.val.at.f(11n, PairM<Word(1n+p)>, ws,
    u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(r, False{}), Fs.Val.term(u, True{})}}), Step.of(p, Some{Fl.View{k, Fl.Val.con{x, Fl.Val.con{r, u}}}})},
    _ => PairM{None{}, None{}}, _ => r0 => PairM.eq(Word(1n+p), r0), _ => {==}, {==},
    step.end(True{}, p, k, x, r, gx))

def step.own.one(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(ws, True{})}) == Step.of(p, Some{Fl.View{k, Fl.Val.con{x, ws}}}) : Maybe<&2, Word(1n+p)>}:
  Vf.val.at.f(12n, PairM<Word(1n+p)>, ws,
    u => PairM{Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Fs.Val.term(u, True{})}), Step.of(p, Some{Fl.View{k, Fl.Val.con{x, u}}})},
    _ => PairM{None{}, None{}}, _ => r => PairM.eq(Word(1n+p), r), _ => {==}, {==},
    a0 => b0 => step.own.two(b0, p, k, x, a0, gx))

def step.own(vs: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Term.con(p, k, Fs.Val.term(vs, True{})) == Step.of(p, Some{Fl.View{k, vs}}) : Maybe<&2, Word(1n+p)>}:
  Vf.val.at.f(12n, PairM<Word(1n+p)>, vs,
    u => PairM{Term.con(p, k, Fs.Val.term(u, True{})), Step.of(p, Some{Fl.View{k, u}})},
    _ => PairM{None{}, None{}}, u => r => @+g: Ss.T(Re.Val.is_good(u, Re.Place.fields{})) -> PairM.eq(Word(1n+p), r), _ => _ => {==}, {==},
    a0 => b0 => g => step.own.one(b0, p, k, a0, Rk.field.good(a0, b0, g)))(good)

def step.tup(a: Fl.Val, +p: Nat, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(b, Re.Place.value{}))) -> {Pg.Program.unword(1n+p, Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, False{})) == Step.of(p, Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, Word(1n+p)>}:
  val.read.elim(Word(1n+p), a, u => PairM{Pg.Program.unword(1n+p, Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, u, b}, False{})), Step.of(p, Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, u, b}))}, {==},
    +k0 => Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k0}, Fs.Val.term(b, False{})}), Term.con(p, k0, Fs.Val.term(b, False{})), Step.of(p, Dr.Pairs(k0, Ds.Strict.fields(15n, b))), term.con(Fs.Val.term(b, False{}), p, k0), step.pairs(b, p, k0, good)),
    +_ => +_ => _ => {==}, +_ => +_ => _ => {==}, {==}, +_ => {==}, +_ => {==}, +_ => {==}, +_ => +_ => +_ => {==})

def bit.term(b: Bool) -> {Pg.Program.bit(b) == Fs.Val.term(Fl.Val.bool(b), False{}) : Bk.Term}:
  match b:
    case True{}: {==}
    case False{}: {==}

def bit.good(b: Bool) -> Ss.T(Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{})):
  match b:
    case True{}: {==}
    case False{}: {==}

# the constructor of a packed word
def step.word(+p: Nat, +c: Bool, +n: Nat, +w: Word(n)) -> {Pg.Program.unword(1n+p, Fs.Val.term(Fl.Val.word{1n+n, WCon{c, w}}, False{})) == Step.of(p, Some{Fl.View{Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(c), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}}}) : Maybe<&2, Word(1n+p)>}:
  +t = {Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.word{n, w}, False{}), Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +k = Pg.Program.name.wcon()
  %Equal.sym(Bk.Term, Pg.Program.bit(c), Fs.Val.term(Fl.Val.bool(c), False{}), bit.term(c)) : {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, _, t}}) == Step.of(p, Some{Fl.View{k, Fl.Val.con{Fl.Val.bool(c), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}}}) : Maybe<&2, Word(1n+p)>}
  Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.bool(c), False{}), t}}), Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.bool(c), False{}), t}),
    Step.of(p, Some{Fl.View{k, Fl.Val.con{Fl.Val.bool(c), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}}}), term.con(Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.bool(c), False{}), t}, p, k), step.own.two(Fl.Val.nil{}, p, k, Fl.Val.bool(c), Fl.Val.word{n, w}, bit.good(c)))

# LEMMA: the word of 1 + p bits that a value is
def step.read(v: Fl.Val, +p: Nat, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Pg.Program.unword(1n+p, Fs.Val.term(v, False{})) == Step.of(p, Dr.Read(v)) : Maybe<&2, Word(1n+p)>}:
  val.read.elim(Word(1n+p), v, u => PairM{Pg.Program.unword(1n+p, Fs.Val.term(u, False{})), Step.of(p, Dr.Read(u))}, {==},
    +_ => {==},
    +a0 => +b0 => eq => step.tup(a0, p, b0, Rf.tup.gb(a0, b0, (%eq : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good))),
    +j0 => +ws0 => eq => Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j0}, Fs.Val.term(ws0, True{})}), Term.con(p, j0, Fs.Val.term(ws0, True{})), Step.of(p, Some{Fl.View{j0, ws0}}), term.con(Fs.Val.term(ws0, True{}), p, j0), step.own(ws0, p, j0, K.and.r(Nat.is_lt(Fl.Val.length(ws0), 16n), Re.Val.is_good(ws0, Re.Place.fields{}), (%eq : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)))),
    {==},
    +n0 => term.con(Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.nat{n0}, False{}), Bk.Term.Lab{Pg.Program.name.unit()}}, p, Nt.Name.succ()),
    +w0 => term.con(Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.word{32n, w0}, False{}), Bk.Term.Lab{Pg.Program.name.unit()}}, p, Nt.Name.u32()),
    +_ => {==},
    +n0 => +c0 => +w0 => step.word(p, c0, n0, w0))

