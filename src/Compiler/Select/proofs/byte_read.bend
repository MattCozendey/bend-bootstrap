# selection: the byte that is read in a value
# ===========================================
#
# Flow reads a byte in the term of a value (Program.unword), and Rt.byte reads it in the value,
# constructor by constructor (done_read.bend: Read). Both read the same.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./rt_kit.bend as Rk
import ./rt_fields.bend as Rf
import ./done_spec.bend as Ds
import ./done_read.bend as Dr
import ./ctor_open.bend as Co
import ../../../Shared/proofs/split.bend as By

# Terms
# -----

def Unit.is(+k: List<&2, Word(8n)>) -> Bool:
  Sd.Name.is_eq(k, Pg.Program.name.unit())

# b, when the label u is ()
def Bit.end(ok: Bool, b: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match ok:
    case True{}:
      b
    case False{}:
      None{}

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
    case True{}:
      {==}
    case False{}:
      {==}

# the pairs t of the name k: two fields
def Term.con(+p: Nat, +k: List<&2, Word(8n)>, t: Bk.Term) -> Maybe<&2, Word(1n+p)>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, b, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{+u}}}:
      Word.end(p, k, u, Term.bit(b), Pg.Program.unword(p, w))
    case _:
      None{}

def nobit.rest(t: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +b: Bk.Term, +no: {Term.bit(b) == None{} : Maybe<&2, Bool>}) -> {None{} == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}) : Maybe<&2, Word(1n+p)>}:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +w, +e}:
      match e:
        case Bk.Term.Lab{+u2}:
          %Equal.sym(Maybe<&2, Bool>, Term.bit(b), None{}, no) : {None{} == Word.end(p, k, u2, _, Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}
          con.nobit(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Unit.is(u2), Pg.Program.unword(p, w))
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
        case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
          {==}
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
          {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Lab{_}:
      {==}

def bit.two(b2: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +t: Bk.Term) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, t}) : Maybe<&2, Word(1n+p)>}:
  match b2:
    case Bk.Term.Lab{+u1}:
      match t:
        case Bk.Term.Tup{Bk.Quan.Q1{}, +w, +e}:
          match e:
            case Bk.Term.Lab{+u2}:
              {\{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}} : @k2: Bool -> @u12: Bool -> @u22: Bool -> {Pg.Program.unword.con(p, k2 && u12 && u22, Pg.Program.unbit(c), Pg.Program.unword(p, w)) == Pg.Program.unword.con(p, k2 && u22, Bit.end(u12, Pg.Program.unbit(c)), Pg.Program.unword(p, w)) : Maybe<&2, Word(1n+p)>}}(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Unit.is(u1), Unit.is(u2))
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
            case Bk.Term.Tup{Bk.Quan.Q1{}, _, _}:
              {==}
            case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
              {==}
            case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
              {==}
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
        case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Bk.Term.Lab{_}:
          {==}
    case Bk.Term.Var{+c0}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Ref{+c0}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Ann{+c0, +c1}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Let{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Typ{+c0}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Min{+c0, +c1}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.All{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Lam{+c0, +c1}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.App{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Sig{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Prj{+c0}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Enu{+c0}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Mat{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Efq{}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Eql{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Rfl{}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Rwt{+c0, +c1, +c2}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +c0, +c1}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Tup{Bk.Quan.Q0{}, +c0, +c1}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})
    case Bk.Term.Tup{Bk.Quan.Q2{}, +c0, +c1}:
      nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{c}, b2}, {==})

def bit.any(b: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>, +t: Bk.Term) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}}) == Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b, t}) : Maybe<&2, Word(1n+p)>}:
  match b:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +b1, +b2}:
      match b1:
        case Bk.Term.Lab{+c}:
          bit.two(b2, p, k, c, t)
        case Bk.Term.Var{+c02}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Ref{+c02}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Ann{+c02, +c12}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Let{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Typ{+c02}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Min{+c02, +c12}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.All{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Lam{+c02, +c12}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.App{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Sig{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Prj{+c02}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Enu{+c02}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Mat{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Efq{}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Eql{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Rfl{}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Rwt{+c02, +c12, +c22}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Tup{Bk.Quan.Q1{}, +c02, +c12}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Tup{Bk.Quan.Q0{}, +c02, +c12}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
        case Bk.Term.Tup{Bk.Quan.Q2{}, +c02, +c12}:
          nobit.rest(t, p, k, Bk.Term.Tup{Bk.Quan.Q1{}, b1, b2}, {==})
    case Bk.Term.Var{+c0}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Ref{+c0}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Ann{+c0, +c1}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Let{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Typ{+c0}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Min{+c0, +c1}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.All{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Lam{+c0, +c1}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.App{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Sig{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Prj{+c0}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Enu{+c0}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Mat{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Efq{}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Eql{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Rfl{}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Rwt{+c0, +c1, +c2}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Tup{Bk.Quan.Q0{}, +c0, +c1}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Tup{Bk.Quan.Q2{}, +c0, +c1}:
      nobit.rest(t, p, k, b, {==})
    case Bk.Term.Lab{+c0}:
      nobit.rest(t, p, k, b, {==})

# LEMMA: a word of 1 + p bits in the pairs t of the name k
def term.con(t: Bk.Term, +p: Nat, +k: List<&2, Word(8n)>) -> {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t}) == Term.con(p, k, t) : Maybe<&2, Word(1n+p)>}:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, +b, +t2}:
      bit.any(b, p, k, t2)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Bk.Term.Lab{_}:
      {==}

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

def bit.own(vs: Fl.Val, +k: List<&2, Word(8n)>, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}:
  match vs:
    case Fl.Val.lab{_}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.rfl{}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.opq{}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.nat{0n}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.nat{1n+(+n0)}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(Fl.Val.nat{1n+n0}, True{})}) == Bit.of(Some{Fl.View{k, Fl.Val.nat{1n+n0}}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.u32{U32{_}}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.word{0n, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(Fl.Val.word{1n+n0, WCon{c0, w0}}, True{})}) == Bit.of(Some{Fl.View{k, Fl.Val.word{1n+n0, WCon{c0, w0}}}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.odd{_}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Term.bit(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Bit.of(Some{Fl.View{k, vs}}) : Maybe<&2, Bool>}, good)
    case Fl.Val.nil{}:
      name.bit(k)
    case Fl.Val.con{+a0, +b0}:
      name.none(k, a0, b0)

def bit.tup(a: Fl.Val, +b: Fl.Val) -> {Term.bit(Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, False{})) == Bit.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, Bool>}:
  match a:
    case Fl.Val.lab{+k0}:
      match b:
        case Fl.Val.lab{+k02}:
          By.bool(Unit.is(k02), e2 => {Bit.end(e2, Pg.Program.unbit(k0)) == Bit.of(Dr.Pairs(k0, Fl.Fields.end(e2))) : Maybe<&2, Bool>}, name.bit(k0), {==})
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
          By.maybe(Fl.Val, Ds.Strict.fields(14n, b0), F => {None{} == Bit.of(Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a0, vs}, F))) : Maybe<&2, Bool>}, {==}, +vs => name.none(k0, a0, vs))
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{+j0, +ws0}:
          %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j0, ws0}}), Nat.is_lt(Fl.Val.length(ws0), 15n), Fl.Val.con{Fl.Val.lab{j0}, ws0}) : {None{} == Bit.of(Dr.Pairs(k0, _)) : Maybe<&2, Bool>}
          By.bool(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j0, ws0}})), Nat.is_lt(Fl.Val.length(ws0), 15n)), e => {None{} == Bit.of(Dr.Pairs(k0, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j0}, ws0}))) : Maybe<&2, Bool>}, name.none(k0, Fl.Val.lab{j0}, ws0), {==})
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.nat{0n}:
          name.none(k0, Fl.Val.lab{Nt.Name.zero()}, Fl.Val.nil{})
        case Fl.Val.nat{1n+(+n0)}:
          name.none(k0, Fl.Val.lab{Nt.Name.succ()}, Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}})
        case Fl.Val.u32{U32{+w0}}:
          name.none(k0, Fl.Val.lab{Nt.Name.u32()}, Fl.Val.con{Fl.Val.word{32n, w0}, Fl.Val.nil{}})
        case Fl.Val.word{0n, _}:
          name.none(k0, Fl.Val.lab{Pg.Program.name.wnil()}, Fl.Val.nil{})
        case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}}:
          name.none(k0, Fl.Val.lab{Pg.Program.name.wcon()}, Fl.Val.con{Fl.Val.bool(c0), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}})
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.con{_, _}:
          {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# No bits
# -------

def zero.none(+k: List<&2, Word(8n)>, +a: Fl.Val, +vs: Fl.Val) -> {None{} == Zero.of(Some{Fl.View{k, Fl.Val.con{a, vs}}}) : Maybe<&2, Word(0n)>}:
  %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wnil()), False{}), False{}, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wnil()))) : {None{} == Pg.Program.unword.nil(_) : Maybe<&2, Word(0n)>}
  {==}

def zero.own(vs: Fl.Val, +k: List<&2, Word(8n)>, good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}:
  match vs:
    case Fl.Val.lab{_}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.rfl{}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.opq{}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.nat{0n}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.nat{1n+(+n0)}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(Fl.Val.nat{1n+n0}, True{})}) == Zero.of(Some{Fl.View{k, Fl.Val.nat{1n+n0}}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.u32{U32{_}}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.word{0n, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(Fl.Val.word{1n+n0, WCon{c0, w0}}, True{})}) == Zero.of(Some{Fl.View{k, Fl.Val.word{1n+n0, WCon{c0, w0}}}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.odd{_}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Pg.Program.unword(0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Fs.Val.term(vs, True{})}) == Zero.of(Some{Fl.View{k, vs}}) : Maybe<&2, Word(0n)>}, good)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a0, +b0}:
      zero.none(k, a0, b0)

def zero.tup(a: Fl.Val, +b: Fl.Val) -> {Pg.Program.unword(0n, Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, a, b}, False{})) == Zero.of(Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a, b})) : Maybe<&2, Word(0n)>}:
  match a:
    case Fl.Val.lab{+k0}:
      match b:
        case Fl.Val.lab{+k02}:
          By.bool(Unit.is(k02), e2 => {Pg.Program.unword.nil(Sd.Name.is_eq(k0, Pg.Program.name.wnil()) && e2) == Zero.of(Dr.Pairs(k0, Fl.Fields.end(e2))) : Maybe<&2, Word(0n)>}, {==}, (%Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k0, Pg.Program.name.wnil()), False{}), False{}, K.and.f(Sd.Name.is_eq(k0, Pg.Program.name.wnil()))) : {Pg.Program.unword.nil(_) == Zero.of(Dr.Pairs(k0, Fl.Fields.end(False{}))) : Maybe<&2, Word(0n)>}; {==}))
        case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
          {==}
        case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
          By.maybe(Fl.Val, Ds.Strict.fields(14n, b0), F => {None{} == Zero.of(Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a0, vs}, F))) : Maybe<&2, Word(0n)>}, {==}, +vs => zero.none(k0, a0, vs))
        case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
          {==}
        case Fl.Val.ctor{+j0, +ws0}:
          %Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j0, ws0}}), Nat.is_lt(Fl.Val.length(ws0), 15n), Fl.Val.con{Fl.Val.lab{j0}, ws0}) : {None{} == Zero.of(Dr.Pairs(k0, _)) : Maybe<&2, Word(0n)>}
          By.bool(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j0, ws0}})), Nat.is_lt(Fl.Val.length(ws0), 15n)), e => {None{} == Zero.of(Dr.Pairs(k0, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j0}, ws0}))) : Maybe<&2, Word(0n)>}, zero.none(k0, Fl.Val.lab{j0}, ws0), {==})
        case Fl.Val.rfl{}:
          {==}
        case Fl.Val.opq{}:
          {==}
        case Fl.Val.nat{0n}:
          zero.none(k0, Fl.Val.lab{Nt.Name.zero()}, Fl.Val.nil{})
        case Fl.Val.nat{1n+(+n0)}:
          zero.none(k0, Fl.Val.lab{Nt.Name.succ()}, Fl.Val.con{Fl.Val.nat{n0}, Fl.Val.nil{}})
        case Fl.Val.u32{U32{+w0}}:
          zero.none(k0, Fl.Val.lab{Nt.Name.u32()}, Fl.Val.con{Fl.Val.word{32n, w0}, Fl.Val.nil{}})
        case Fl.Val.word{0n, _}:
          zero.none(k0, Fl.Val.lab{Pg.Program.name.wnil()}, Fl.Val.nil{})
        case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}}:
          zero.none(k0, Fl.Val.lab{Pg.Program.name.wcon()}, Fl.Val.con{Fl.Val.bool(c0), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}})
        case Fl.Val.odd{_}:
          {==}
        case Fl.Val.fun{_, _}:
          {==}
        case Fl.Val.exp{_, _}:
          {==}
        case Fl.Val.nil{}:
          {==}
        case Fl.Val.con{_, _}:
          {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# LEMMA: the word of no bits that a value is
def zero.read(v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Pg.Program.unword(0n, Fs.Val.term(v, False{})) == Zero.of(Dr.Read(v)) : Maybe<&2, Word(0n)>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      zero.tup(a0, b0)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{+j0, +ws0}:
      zero.own(ws0, j0, K.and.r(Nat.is_lt(Fl.Val.length(ws0), 16n), Re.Val.is_good(ws0, Re.Place.fields{}), good))
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# One bit and more
# ----------------

# the pairs of k end after the fields x and r; e says with the label ()
def step.end(e: Bool, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && e, Term.bit(Fs.Val.term(x, False{})), Pg.Program.unword(p, Fs.Val.term(r, False{}))) ==
    Step.of(p, Dr.Pairs(k, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{x, vs}, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{r, vs}, Fl.Fields.end(e))))) : Maybe<&2, Word(1n+p)>}:
  match e:
    case True{}:
      +w = Pg.Program.unword(p, Fs.Val.term(r, False{}))
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), e), Sd.Name.is_eq(k, Pg.Program.name.wcon()), K.and.t(Sd.Name.is_eq(k, Pg.Program.name.wcon()))) : {Pg.Program.unword.con(p, _, Term.bit(Fs.Val.term(x, False{})), w) == Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Bit.of(Dr.Read(x)), w) : Maybe<&2, Word(1n+p)>}
      %{\{Fl.Val.lab: _ => +good2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => +good2 => {==}; \{Bk.Quan.Q1: +a0 => +b0 => +good2 => bit.tup(a0, b0); \{Bk.Quan.Q2: _ => _ => +good2 => {==}; \{}}}}; \{Fl.Val.ctor: +j0 => +ws0 => +good2 => bit.own(ws0, j0, K.and.r(Nat.is_lt(Fl.Val.length(ws0), 16n), Re.Val.is_good(ws0, Re.Place.fields{}), good2)); \{Fl.Val.rfl: +good2 => {==}; \{Fl.Val.opq: +good2 => {==}; \{Fl.Val.nat: \{Zero: +good2 => {==}; \{Succ: _ => +good2 => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => +good2 => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => +good2 => {==}; \{Succ: _ => \{WCon: _ => _ => +good2 => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => +good2 => {==}; \{Fl.Val.fun: _ => _ => +good2 => {==}; \{Fl.Val.exp: _ => _ => +good2 => {==}; \{Fl.Val.nil: +good2 => {==}; \{Fl.Val.con: _ => _ => +good2 => {==}; \{}}}}}}}}}}}}}} : @v2: Fl.Val -> @+good2: Ss.T(Re.Val.is_good(v2, Re.Place.value{})) -> {Term.bit(Fs.Val.term(v2, False{})) == Bit.of(Dr.Read(v2)) : Maybe<&2, Bool>}}(x, gx) : {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Term.bit(Fs.Val.term(x, False{})), w) == Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()), _, w) : Maybe<&2, Word(1n+p)>}
      {==}
    case False{}:
      +w = Pg.Program.unword(p, Fs.Val.term(r, e))
      %Equal.sym(Bool, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), e), e, K.and.f(Sd.Name.is_eq(k, Pg.Program.name.wcon()))) : {Pg.Program.unword.con(p, _, Term.bit(Fs.Val.term(x, e)), w) == None{} : Maybe<&2, Word(1n+p)>}
      Equal.sym(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword.con(p, e, Term.bit(Fs.Val.term(x, e)), w), {==})

# a label in the place of the bit
def step.lab(+p: Nat, ok: Bool, k: Bool, +w: Maybe<&2, Word(p)>) -> {Pg.Program.unword.con(p, ok, None{}, w) == Pg.Program.unword.con(p, k, None{}, w) : Maybe<&2, Word(1n+p)>}:
  Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword.con(p, ok, None{}, w), None{}, Pg.Program.unword.con(p, k, None{}, w), Equal.sym(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword.con(p, ok, None{}, w), con.nobit(p, ok, w)), con.nobit(p, k, w))

# a constructor of one field right after the label; b: it is a leaf of an array
def con.leaf(b: Bool, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +y: Fl.Val, ws: Fl.Val, h: {Dr.Is.last(ws) == True{} : Bool}) ->
  {None{} == Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}})))) : Maybe<&2, Word(1n+p)>}:
  match b ws h:
    case True{} _ _:
      {==}
    case False{} Fl.Val.lab{_} _:
      {==}
    case False{} Fl.Val.rfl{} _:
      {==}
    case False{} Fl.Val.opq{} _:
      {==}
    case False{} Fl.Val.tup{_, _, _} _:
      {==}
    case False{} Fl.Val.ctor{_, _} _:
      {==}
    case False{} Fl.Val.nat{_} _:
      {==}
    case False{} Fl.Val.u32{_} _:
      {==}
    case False{} Fl.Val.word{_, _} _:
      {==}
    case False{} Fl.Val.odd{_} _:
      {==}
    case False{} Fl.Val.fun{_, _} _:
      {==}
    case False{} Fl.Val.exp{_, _} _:
      {==}
    case False{} Fl.Val.nil{} f:
      K.ff({None{} == Step.of(p, Dr.Pairs(k, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{y, ws}}))) : Maybe<&2, Word(1n+p)>}, f)
    case False{} Fl.Val.con{_, _} _:
      {==}

# a constructor of the name j right after the label k
def step.ctor(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>) -> {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j}, Fs.Val.term(ws, True{})}) == Step.of(p, Dr.Pairs(k, Ds.Fields.open(Some{Fl.View{j, ws}}, 15n))) : Maybe<&2, Word(1n+p)>}:
  match ws:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a0, +b0}:
      match b0:
        case Fl.Val.lab{+k0}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.tup{Bk.Quan.Q0{}, +a02, +b02}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.tup{Bk.Quan.Q1{}, +a02, +b02}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.tup{Bk.Quan.Q2{}, +a02, +b02}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.ctor{+j0, +ws0}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.rfl{}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.opq{}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.nat{0n}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.nat{1n+(+n0)}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, Fl.Val.nat{1n+n0}, {==})
        case Fl.Val.u32{U32{+w0}}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.word{0n, +w0}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, Fl.Val.word{1n+n0, WCon{c0, w0}}, {==})
        case Fl.Val.odd{+k0}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.fun{+f0, +vs0}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.exp{+f0, +vs0}:
          con.leaf(Sd.Name.is_eq(j, Sl.Name.leaf()), p, k, j, a0, b0, {==})
        case Fl.Val.nil{}:
          By.bool(Sd.Name.is_eq(j, Sl.Name.leaf()), b => {Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, None{}, Pg.Program.unword(p, Fs.Val.term(a0, False{}))) == Step.of(p, Dr.Pairs(k, Bool.pick(Maybe<&2, Fl.Val>, b, None{}, Fl.Fields.ctor(True{}, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{a0, Fl.Val.nil{}}})))) : Maybe<&2, Word(1n+p)>}, Equal.sym(Maybe<&2, Word(1n+p)>, None{}, Pg.Program.unword.con(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, None{}, Pg.Program.unword(p, Fs.Val.term(a0, False{}))), con.nobit(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, Pg.Program.unword(p, Fs.Val.term(a0, False{})))), step.lab(p, Sd.Name.is_eq(k, Pg.Program.name.wcon()) && True{}, Sd.Name.is_eq(k, Pg.Program.name.wcon()), Pg.Program.unword(p, Fs.Val.term(a0, False{}))))
        case Fl.Val.con{+a02, +b02}:
          By.bool(Nat.is_lt(2n+Fl.Val.length(b02), 15n), e => {None{} == Step.of(p, Dr.Pairs(k, Fl.Fields.ctor(e, Fl.Val.con{Fl.Val.lab{j}, Fl.Val.con{a0, Fl.Val.con{a02, b02}}}))) : Maybe<&2, Word(1n+p)>}, {==}, {==})

# two fields of a constructor k
def step.own.two(ws: Fl.Val, +p: Nat, +k: List<&2, Word(8n)>, +x: Fl.Val, +r: Fl.Val, +gx: Ss.T(Re.Val.is_good(x, Re.Place.value{}))) ->
  {Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(x, False{}), Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(r, False{}), Fs.Val.term(ws, True{})}}) == Step.of(p, Some{Fl.View{k, Fl.Val.con{x, Fl.Val.con{r, ws}}}}) : Maybe<&2, Word(1n+p)>}:
  match ws:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(_)}:
      {==}
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(_), WCon{_, _}}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      step.end(True{}, p, k, x, r, gx)
    case Fl.Val.con{_, _}:
      {==}

# LEMMA: the word of 1 + p bits that a value is
def step.read(v: Fl.Val, +p: Nat, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> {Pg.Program.unword(1n+p, Fs.Val.term(v, False{})) == Step.of(p, Dr.Read(v)) : Maybe<&2, Word(1n+p)>}:
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q0{}, _, _}:
      {==}
    case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      {\{Fl.Val.lab: +k0 => Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k0}, Fs.Val.term(b0, False{})}), Term.con(p, k0, Fs.Val.term(b0, False{})), Step.of(p, Dr.Pairs(k0, Ds.Strict.fields(15n, b0))), term.con(Fs.Val.term(b0, False{}), p, k0), {\{Fl.Val.lab: +k04 => +good22 => By.bool(Unit.is(k04), e => {None{} == Step.of(p, Dr.Pairs(k0, Fl.Fields.end(e))) : Maybe<&2, Word(1n+p)>}, {==}, {==}); \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => +good22 => {==}; \{Bk.Quan.Q1: +a05 => +b04 => +good22 => {\{Fl.Val.lab: +k03 => By.bool(Unit.is(k03), e4 => {None{} == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs24 => Fl.Val.con{a05, vs24}, Fl.Fields.end(e4)))) : Maybe<&2, Word(1n+p)>}, {==}, {==}); \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => {==}; \{Bk.Quan.Q1: +a04 => \{Fl.Val.lab: +k02 => step.end(Unit.is(k02), p, k0, a05, a04, Rf.tup.ga(a05, b04, good22)); \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => {==}; \{Bk.Quan.Q1: +a022 => +b022 => By.maybe(Fl.Val, Ds.Strict.fields(12n, b022), F => {None{} == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{a05, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{a04, vs22}, Maybe.map(&2, Fl.Val, Fl.Val, vs22 => Fl.Val.con{a022, vs22}, F))))) : Maybe<&2, Word(1n+p)>}, {==}, _ => {==}); \{Bk.Quan.Q2: _ => _ => {==}; \{}}}}; \{Fl.Val.ctor: +j02 => +ws02 => (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j02, ws02}}), Nat.is_lt(Fl.Val.length(ws02), 13n), Fl.Val.con{Fl.Val.lab{j02}, ws02}) : {None{} == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{a05, vs4}, Maybe.map(&2, Fl.Val, Fl.Val, vs4 => Fl.Val.con{a04, vs4}, _)))) : Maybe<&2, Word(1n+p)>}; By.bool(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j02, ws02}})), Nat.is_lt(Fl.Val.length(ws02), 13n)), e2 => {None{} == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{a05, vs3}, Maybe.map(&2, Fl.Val, Fl.Val, vs3 => Fl.Val.con{a04, vs3}, Fl.Fields.ctor(e2, Fl.Val.con{Fl.Val.lab{j02}, ws02}))))) : Maybe<&2, Word(1n+p)>}, {==}, {==})); \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.nat: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => {==}; \{Succ: _ => \{WCon: _ => _ => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}}; \{Bk.Quan.Q2: _ => _ => {==}; \{}}}}; \{Fl.Val.ctor: +j03 => \{Fl.Val.lab: _ => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => {==}; \{Bk.Quan.Q1: _ => _ => {==}; \{Bk.Quan.Q2: _ => _ => {==}; \{}}}}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.nat: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => {==}; \{Succ: _ => \{WCon: _ => _ => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: step.end(True{}, p, k0, a05, Fl.Val.lab{j03}, Rf.tup.ga(a05, b04, good22)); \{Fl.Val.con: +a032 => +b032 => (%Dr.open.ctor(Ds.View.leaf(Some{Fl.View{j03, Fl.Val.con{a032, b032}}}), Nat.is_lt(1n+Fl.Val.length(b032), 14n), Fl.Val.con{Fl.Val.lab{j03}, Fl.Val.con{a032, b032}}) : {None{} == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs5 => Fl.Val.con{a05, vs5}, _))) : Maybe<&2, Word(1n+p)>}; By.bool(Bool.and(Bool.not(Ds.View.leaf(Some{Fl.View{j03, Fl.Val.con{a032, b032}}})), Nat.is_lt(1n+Fl.Val.length(b032), 14n)), e3 => {None{} == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs23 => Fl.Val.con{a05, vs23}, Fl.Fields.ctor(e3, Fl.Val.con{Fl.Val.lab{j03}, Fl.Val.con{a032, b032}})))) : Maybe<&2, Word(1n+p)>}, {==}, {==})); \{}}}}}}}}}}}}}}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.nat: \{Zero: step.end(True{}, p, k0, a05, Fl.Val.lab{Nt.Name.zero()}, Rf.tup.ga(a05, b04, good22)); \{Succ: _ => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => step.end(True{}, p, k0, a05, Fl.Val.lab{Pg.Program.name.wnil()}, Rf.tup.ga(a05, b04, good22)); \{Succ: _ => \{WCon: _ => _ => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @y2: Fl.Val -> {Term.con(p, k0, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a05, False{}), Fs.Val.term(y2, False{})}) == Step.of(p, Dr.Pairs(k0, Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a05, vs}, Ds.Strict.fields(14n, y2)))) : Maybe<&2, Word(1n+p)>}}(b04); \{Bk.Quan.Q2: _ => _ => +good22 => {==}; \{}}}}; \{Fl.Val.ctor: +j04 => +ws03 => +good22 => step.ctor(ws03, p, k0, j04); \{Fl.Val.rfl: +good22 => {==}; \{Fl.Val.opq: +good22 => {==}; \{Fl.Val.nat: \{Zero: +good22 => {==}; \{Succ: +n02 => +good22 => step.lab(p, Sd.Name.is_eq(k0, Pg.Program.name.wcon()) && True{}, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), Pg.Program.unword(p, Fs.Val.term(Fl.Val.nat{n02}, False{}))); \{}}}; \{Fl.Val.u32: \{U32: +w02 => +good22 => step.lab(p, Sd.Name.is_eq(k0, Pg.Program.name.wcon()) && True{}, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), Pg.Program.unword(p, Fs.Val.term(Fl.Val.word{32n, w02}, False{}))); \{}}; \{Fl.Val.word: \{Zero: _ => +good22 => {==}; \{Succ: _ => \{WCon: _ => _ => +good22 => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => +good22 => {==}; \{Fl.Val.fun: _ => _ => +good22 => {==}; \{Fl.Val.exp: _ => _ => +good22 => {==}; \{Fl.Val.nil: +good22 => {==}; \{Fl.Val.con: _ => _ => +good22 => {==}; \{}}}}}}}}}}}}}} : @b2: Fl.Val -> @+good22: Ss.T(Re.Val.is_good(b2, Re.Place.value{})) -> {Term.con(p, k0, Fs.Val.term(b2, False{})) == Step.of(p, Dr.Pairs(k0, Ds.Strict.fields(15n, b2))) : Maybe<&2, Word(1n+p)>}}(b0, Rf.tup.gb(a0, b0, good))); \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => {==}; \{Bk.Quan.Q1: _ => _ => {==}; \{Bk.Quan.Q2: _ => _ => {==}; \{}}}}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.nat: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => {==}; \{Succ: _ => \{WCon: _ => _ => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: _ => _ => {==}; \{}}}}}}}}}}}}}} : @a2: Fl.Val -> {Pg.Program.unword(1n+p, Fs.Val.term(Fl.Val.tup{Bk.Quan.Q1{}, a2, b0}, False{})) == Step.of(p, Dr.Read(Fl.Val.tup{Bk.Quan.Q1{}, a2, b0})) : Maybe<&2, Word(1n+p)>}}(a0)
    case Fl.Val.tup{Bk.Quan.Q2{}, _, _}:
      {==}
    case Fl.Val.ctor{+j0, +ws0}:
      Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{j0}, Fs.Val.term(ws0, True{})}), Term.con(p, j0, Fs.Val.term(ws0, True{})), Step.of(p, Some{Fl.View{j0, ws0}}), term.con(Fs.Val.term(ws0, True{}), p, j0), {\{Fl.Val.lab: _ => +good2 => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => +good2 => {==}; \{Bk.Quan.Q1: _ => _ => +good2 => {==}; \{Bk.Quan.Q2: _ => _ => +good2 => {==}; \{}}}}; \{Fl.Val.ctor: _ => _ => +good2 => {==}; \{Fl.Val.rfl: +good2 => {==}; \{Fl.Val.opq: +good2 => {==}; \{Fl.Val.nat: \{Zero: +good2 => {==}; \{Succ: _ => +good2 => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => +good2 => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => +good2 => {==}; \{Succ: _ => \{WCon: _ => _ => +good2 => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => +good2 => {==}; \{Fl.Val.fun: _ => _ => +good2 => {==}; \{Fl.Val.exp: _ => _ => +good2 => {==}; \{Fl.Val.nil: +good2 => {==}; \{Fl.Val.con: +a03 => +b03 => +good2 => {\{Fl.Val.lab: _ => {==}; \{Fl.Val.tup: \{Bk.Quan.Q0: _ => _ => {==}; \{Bk.Quan.Q1: _ => _ => {==}; \{Bk.Quan.Q2: _ => _ => {==}; \{}}}}; \{Fl.Val.ctor: _ => _ => {==}; \{Fl.Val.rfl: {==}; \{Fl.Val.opq: {==}; \{Fl.Val.nat: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Fl.Val.u32: \{U32: _ => {==}; \{}}; \{Fl.Val.word: \{Zero: _ => {==}; \{Succ: _ => \{WCon: _ => _ => {==}; \{}}; \{}}}; \{Fl.Val.odd: _ => {==}; \{Fl.Val.fun: _ => _ => {==}; \{Fl.Val.exp: _ => _ => {==}; \{Fl.Val.nil: {==}; \{Fl.Val.con: +a02 => +b02 => step.own.two(b02, p, j0, a03, a02, Rk.field.good(a03, b03, good2)); \{}}}}}}}}}}}}}} : @ws2: Fl.Val -> {Term.con(p, j0, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(a03, False{}), Fs.Val.term(ws2, True{})}) == Step.of(p, Some{Fl.View{j0, Fl.Val.con{a03, ws2}}}) : Maybe<&2, Word(1n+p)>}}(b03); \{}}}}}}}}}}}}}} : @vs2: Fl.Val -> @+good2: Ss.T(Re.Val.is_good(vs2, Re.Place.fields{})) -> {Term.con(p, j0, Fs.Val.term(vs2, True{})) == Step.of(p, Some{Fl.View{j0, vs2}}) : Maybe<&2, Word(1n+p)>}}(ws0, K.and.r(Nat.is_lt(Fl.Val.length(ws0), 16n), Re.Val.is_good(ws0, Re.Place.fields{}), good)))
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.nat{0n}:
      {==}
    case Fl.Val.nat{1n+(+n0)}:
      term.con(Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.nat{n0}, False{}), Bk.Term.Lab{Pg.Program.name.unit()}}, p, Nt.Name.succ())
    case Fl.Val.u32{U32{+w0}}:
      term.con(Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.word{32n, w0}, False{}), Bk.Term.Lab{Pg.Program.name.unit()}}, p, Nt.Name.u32())
    case Fl.Val.word{0n, _}:
      {==}
    case Fl.Val.word{1n+(+n0), WCon{+c0, +w0}}:
      +t = {Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.word{n0, w0}, False{}), Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
      +k = Pg.Program.name.wcon()
      %Equal.sym(Bk.Term, Pg.Program.bit(c0), Fs.Val.term(Fl.Val.bool(c0), False{}), By.bool(c0, b => {Pg.Program.bit(b) == Fs.Val.term(Fl.Val.bool(b), False{}) : Bk.Term}, {==}, {==})) : {Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, _, t}}) == Step.of(p, Some{Fl.View{k, Fl.Val.con{Fl.Val.bool(c0), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}}}}) : Maybe<&2, Word(1n+p)>}
      Equal.trans(Maybe<&2, Word(1n+p)>, Pg.Program.unword(1n+p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.bool(c0), False{}), t}}), Term.con(p, k, Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.bool(c0), False{}), t}), Step.of(p, Some{Fl.View{k, Fl.Val.con{Fl.Val.bool(c0), Fl.Val.con{Fl.Val.word{n0, w0}, Fl.Val.nil{}}}}}), term.con(Bk.Term.Tup{Bk.Quan.Q1{}, Fs.Val.term(Fl.Val.bool(c0), False{}), t}, p, k), step.own.two(Fl.Val.nil{}, p, k, Fl.Val.bool(c0), Fl.Val.word{n0, w0}, By.bool(c0, b22 => Ss.T(Re.Val.is_good(Fl.Val.bool(b22), Re.Place.value{})), {==}, {==})))
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
