# A book of few nodes in its data form is small
# =============================================
#
# The laws of the builder ask for fewer than 2^25 nodes (Book.nodes of ../program.bend: a term with its indexes). The data form of a book (Form.size of ../../../Program/impl.bend) has at least as many.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../../Shared/proofs/nat.bend as Na
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Flat/proofs/plain.bend as Pl
import ../program.bend as Bp

# LEMMA: a term
def term(t: Bk.Term) -> Li.Le(Pl.Term.units(t), Pg.Form.size.term(t)):
  match t:
    case Bk.Term.Var{+i}:
      Li.le([i, Nat.mul(3n, i)], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{7n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      Li.le([Pl.Term.units(x), Pl.Term.units(T), Pg.Form.size.term(x), Pg.Form.size.term(T)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{5n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(x), term(T), Unit{}), {==})
    case Bk.Term.Let{_, +v, +f}:
      Li.le([Pl.Term.units(v), Pl.Term.units(f), Pg.Form.size.term(v), Pg.Form.size.term(f)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{9n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(v), term(f), Unit{}), {==})
    case Bk.Term.Typ{+q}:
      Li.le([Pl.Term.units(q), Pg.Form.size.term(q)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{4n}, Li.E.v{1n}}, (term(q), Unit{}), {==})
    case Bk.Term.Min{+a, +b}:
      Li.le([Pl.Term.units(a), Pl.Term.units(b), Pg.Form.size.term(a), Pg.Form.size.term(b)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{5n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(a), term(b), Unit{}), {==})
    case Bk.Term.All{_, +A, +B}:
      Li.le([Pl.Term.units(A), Pl.Term.units(B), Pg.Form.size.term(A), Pg.Form.size.term(B)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{9n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(A), term(B), Unit{}), {==})
    case Bk.Term.Lam{_, +f}:
      Li.le([Pl.Term.units(f), Pg.Form.size.term(f)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}, (term(f), Unit{}), {==})
    case Bk.Term.App{_, +f, +x}:
      Li.le([Pl.Term.units(f), Pl.Term.units(x), Pg.Form.size.term(f), Pg.Form.size.term(x)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{9n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(f), term(x), Unit{}), {==})
    case Bk.Term.Sig{_, +A, +B}:
      Li.le([Pl.Term.units(A), Pl.Term.units(B), Pg.Form.size.term(A), Pg.Form.size.term(B)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{9n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(A), term(B), Unit{}), {==})
    case Bk.Term.Tup{_, +a, +b}:
      Li.le([Pl.Term.units(a), Pl.Term.units(b), Pg.Form.size.term(a), Pg.Form.size.term(b)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{9n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (term(a), term(b), Unit{}), {==})
    case Bk.Term.Prj{+h}:
      Li.le([Pl.Term.units(h), Pg.Form.size.term(h)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{4n}, Li.E.v{1n}}, (term(h), Unit{}), {==})
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      Li.le([Pl.Term.units(h), Pl.Term.units(m), Pg.Form.size.term(h), Pg.Form.size.term(m), Pg.Form.size.name(k)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{6n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, (term(h), term(m), Unit{}), {==})
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      Li.le([Pl.Term.units(a), Pl.Term.units(b), Pl.Term.units(T), Pg.Form.size.term(a), Pg.Form.size.term(b), Pg.Form.size.term(T)], [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{1n}, Li.E.v{4n}}, Li.Two{Li.E.v{2n}, Li.E.v{5n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.a{Li.E.k{6n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}, (term(a), term(b), term(T), Unit{}), {==})
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      Li.le([Pl.Term.units(e), Pl.Term.units(P), Pl.Term.units(f), Pg.Form.size.term(e), Pg.Form.size.term(P), Pg.Form.size.term(f)], [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{1n}, Li.E.v{4n}}, Li.Two{Li.E.v{2n}, Li.E.v{5n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.a{Li.E.k{6n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}, (term(e), term(P), term(f), Unit{}), {==})

# LEMMA: the defs of a book
def defs(ds: List<&2, Bk.Def>) -> Li.Le(Bp.Book.nodes(ds), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      Li.le([Pl.Term.units(T), Pl.Term.units(v), Bp.Book.nodes(rest), Pg.Form.size.term(T), Pg.Form.size.term(v), Pg.Form.size.defs(rest), Pg.Form.size.name(k)], [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{1n}, Li.E.v{4n}}, Li.Two{Li.E.v{2n}, Li.E.v{5n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.a{Li.E.k{5n}, Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}, Li.E.v{5n}}}, (term(T), term(v), defs(rest), Unit{}), {==})

# LEMMA: a book whose program is not too large for the one machine (Pg.Form.size.defs, as ../../../Targets/Spirv/Build/proofs/plain_code.bend has it) is small
def small(+ds: List<&2, Bk.Def>, few: {Nat.is_le(Pg.Form.size.defs(ds), U32.to_nat(4186111)) == True{} : Bool}) -> {Nat.is_lt(Bp.Book.nodes(ds), U32.to_nat(33554432)) == True{} : Bool}:
  K.le.lt.lt(Bp.Book.nodes(ds), U32.to_nat(4186111), U32.to_nat(33554432), K.le.trans(Bp.Book.nodes(ds), Pg.Form.size.defs(ds), U32.to_nat(4186111), defs(ds), few), (%Na.lt.to(4186111, 33554432) : {_ == True{} : Bool}; {==}))
