# flat: a block of a def asks for few words
# =========================================
#
# words.bend bounds what the naive code of a def costs, and asks.bend what its plain code
# asks for. Here are the sizes of the term and the blocks around this code.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../../Shared/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Runtime/proofs/gc_num.bend as N
import ../../../Shared/proofs/half.bend as H
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./spec.bend as Sp
import ./good.bend as G
import ./sides.bend as S
import ./cost.bend as C
import ./asks.bend as A
import ./words.bend as W
import ../../../Shared/proofs/nums.bend as Nu

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# The words of a term
# -------------------

# at most 4 for each node of the term in the data form, with the words that Lam.spare finds
def words.spare(t: Bk.Term) -> {Nat.is_le(Nat.add(C.Lam.spare(t), C.Term.words(t)), Nat.mul(4n, Pg.Form.size.term(t))) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      Li.lin([i], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.mul{4n, Li.Ex.v{0n}}}}}, {==}, {==})
    case Bk.Term.Ann{+x, +T}:
      Li.lin([C.Term.words(x), Pg.Form.size.term(x), Pg.Form.size.term(T), C.Lam.spare(x)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, (words.spare(x), {==}))
    case Bk.Term.Let{_, +a, +b}:
      Li.lin([C.Term.words(a), Pg.Form.size.term(a), C.Term.words(b), Pg.Form.size.term(b), C.Lam.spare(a), C.Lam.spare(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (words.spare(a), (words.spare(b), {==})))
    case Bk.Term.Min{+a, +b}:
      Li.lin([C.Term.words(a), Pg.Form.size.term(a), C.Term.words(b), Pg.Form.size.term(b), C.Lam.spare(a), C.Lam.spare(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (words.spare(a), (words.spare(b), {==})))
    case Bk.Term.Lam{_, +x}:
      Li.lin([C.Term.words(x), Pg.Form.size.term(x), C.Lam.spare(x)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{1n}}}}, {==}, (words.spare(x), {==}))
    case Bk.Term.App{_, +a, +b}:
      Li.lin([C.Term.words(a), Pg.Form.size.term(a), C.Term.words(b), Pg.Form.size.term(b), C.Lam.spare(a), C.Lam.spare(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (words.spare(a), (words.spare(b), {==})))
    case Bk.Term.Tup{_, +a, +b}:
      Li.lin([C.Term.words(a), Pg.Form.size.term(a), C.Term.words(b), Pg.Form.size.term(b), C.Lam.spare(a), C.Lam.spare(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (words.spare(a), (words.spare(b), {==})))
    case Bk.Term.Prj{+x}:
      Li.lin([C.Term.words(x), Pg.Form.size.term(x), C.Lam.spare(x)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}}, {==}, (words.spare(x), {==}))
    case Bk.Term.Mat{+k, +a, +b}:
      +n = Nat.mul(Nu.n72(), List.length(&2, Word(8n), k))
      Li.lin([C.Term.words(a), Pg.Form.size.term(a), C.Term.words(b), Pg.Form.size.term(b), n, C.Lam.spare(a), C.Lam.spare(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}}, {==}, (words.spare(a), (words.spare(b), {==})))
    case Bk.Term.Rwt{+a, +P, +b}:
      Li.lin([C.Term.words(a), Pg.Form.size.term(a), C.Term.words(b), Pg.Form.size.term(b), Pg.Form.size.term(P), C.Lam.spare(a), C.Lam.spare(b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}}}, {==}, (words.spare(a), (words.spare(b), {==})))
    case Bk.Term.Ref{+k}:
      +n = Pg.Form.size.name(k)
      Li.lin([n], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, {==}, {==})
    case Bk.Term.Typ{+x}:
      Li.lin([Pg.Form.size.term(x)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, {==}, {==})
    case Bk.Term.All{_, +a, +b}:
      Li.lin([Pg.Form.size.term(a), Pg.Form.size.term(b)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, {==})
    case Bk.Term.Sig{_, +a, +b}:
      Li.lin([Pg.Form.size.term(a), Pg.Form.size.term(b)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}}, {==}, {==})
    case Bk.Term.Enu{+ks}:
      Li.lin([Pg.Form.size.names(ks)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, {==}, {==})
    case Bk.Term.Lab{+k}:
      +n = Pg.Form.size.name(k)
      Li.lin([n], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, {==}, {==})
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      Li.lin([Pg.Form.size.term(a), Pg.Form.size.term(b), Pg.Form.size.term(T)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, {==})
    case Bk.Term.Rfl{}:
      {==}

def words.form(+t: Bk.Term) -> {Nat.is_le(C.Term.words(t), Nat.mul(4n, Pg.Form.size.term(t))) == True{} : Bool}:
  K.le.trans(C.Term.words(t), Nat.add(C.Lam.spare(t), C.Term.words(t)), Nat.mul(4n, Pg.Form.size.term(t)), Li.lin([C.Lam.spare(t), C.Term.words(t)], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, {==}, {==}), words.spare(t))

def one.up(+w: Nat, +u: Nat, +h: {Nat.is_le(w, u) == True{} : Bool}) -> K.P2({Nat.is_le(w, u) == True{} : Bool}, {Nat.is_le(w, 1n+u) == True{} : Bool}):
  (h, K.le.trans(w, u, 1n+u, h, K.le.succ(u, u, K.le.refl(u))))

# at most 31 for each unit of the term, and one more with the words that Lam.spare finds
def Units(t: Bk.Term) -> Data:
  K.P2({Nat.is_le(C.Term.words(t), Nat.mul(Nu.n31(), Pl.Term.units(t))) == True{} : Bool}, {Nat.is_le(Nat.add(C.Lam.spare(t), C.Term.words(t)), 1n+Nat.mul(Nu.n31(), Pl.Term.units(t))) == True{} : Bool})

def units.fst(+t: Bk.Term, h: Units(t)) -> {Nat.is_le(C.Term.words(t), Nat.mul(Nu.n31(), Pl.Term.units(t))) == True{} : Bool}:
  (x, _) = h
  x

def units.snd(+t: Bk.Term, h: Units(t)) -> {Nat.is_le(Nat.add(C.Lam.spare(t), C.Term.words(t)), 1n+Nat.mul(Nu.n31(), Pl.Term.units(t))) == True{} : Bool}:
  (_, x) = h
  x

def words.units(t: Bk.Term) -> Units(t):
  match t:
    case Bk.Term.Var{+i}:
      one.up(C.Term.words(Bk.Term.Var{i}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Var{i})), Li.lin([i], Nil{}, Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.mul{8n, Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}))
    case Bk.Term.Ann{+x, +T}:
      one.up(C.Term.words(Bk.Term.Ann{x, T}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Ann{x, T})), Li.lin([C.Term.words(x), Pl.Term.units(x), Pl.Term.units(T)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, {==}, (units.fst(x, words.units(x)), {==})))
    case Bk.Term.Let{+q, +a, +b}:
      one.up(C.Term.words(Bk.Term.Let{q, a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Let{q, a, b})), Li.lin([C.Term.words(a), Pl.Term.units(a), C.Term.words(b), Pl.Term.units(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (units.fst(a, words.units(a)), (units.fst(b, words.units(b)), {==}))))
    case Bk.Term.Min{+a, +b}:
      one.up(C.Term.words(Bk.Term.Min{a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Min{a, b})), Li.lin([C.Term.words(a), Pl.Term.units(a), C.Term.words(b), Pl.Term.units(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (units.fst(a, words.units(a)), (units.fst(b, words.units(b)), {==}))))
    case Bk.Term.Lam{+q, +x}:
      (Li.lin([C.Term.words(x), Pl.Term.units(x)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (units.fst(x, words.units(x)), {==})),
        Li.lin([C.Term.words(x), Pl.Term.units(x)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, {==}, (units.fst(x, words.units(x)), {==})))
    case Bk.Term.App{+q, +a, +b}:
      one.up(C.Term.words(Bk.Term.App{q, a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.App{q, a, b})), Li.lin([C.Term.words(a), Pl.Term.units(a), C.Term.words(b), Pl.Term.units(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n28()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (units.fst(a, words.units(a)), (units.fst(b, words.units(b)), {==}))))
    case Bk.Term.Tup{+q, +a, +b}:
      one.up(C.Term.words(Bk.Term.Tup{q, a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Tup{q, a, b})), Li.lin([C.Term.words(a), Pl.Term.units(a), C.Term.words(b), Pl.Term.units(b)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (units.fst(a, words.units(a)), (units.fst(b, words.units(b)), {==}))))
    case Bk.Term.Prj{+x}:
      (Li.lin([C.Term.words(x), Pl.Term.units(x)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (units.fst(x, words.units(x)), {==})),
        Li.lin([C.Term.words(x), Pl.Term.units(x), C.Lam.spare(x)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, {==}, (units.snd(x, words.units(x)), {==})))
    case Bk.Term.Mat{+k, +a, +b}:
      one.up(C.Term.words(Bk.Term.Mat{k, a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Mat{k, a, b})), Li.lin([C.Term.words(a), Pl.Term.units(a), C.Term.words(b), Pl.Term.units(b), C.Lam.spare(a)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n30()}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{0n}}, Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}}}, {==}, (units.snd(a, words.units(a)), (units.fst(b, words.units(b)), {==}))))
    case Bk.Term.Rwt{+a, +P, +b}:
      one.up(C.Term.words(Bk.Term.Rwt{a, P, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Rwt{a, P, b})), Li.lin([C.Term.words(a), Pl.Term.units(a), C.Term.words(b), Pl.Term.units(b), Pl.Term.units(P)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{Nu.n16()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}}}, {==}, (units.fst(a, words.units(a)), (units.fst(b, words.units(b)), {==}))))
    case Bk.Term.Typ{+x}:
      one.up(C.Term.words(Bk.Term.Typ{x}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Typ{x})), Li.lin([Pl.Term.units(x)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}))
    case Bk.Term.All{+q, +a, +b}:
      one.up(C.Term.words(Bk.Term.All{q, a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.All{q, a, b})), Li.lin([Pl.Term.units(a), Pl.Term.units(b)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}))
    case Bk.Term.Sig{+q, +a, +b}:
      one.up(C.Term.words(Bk.Term.Sig{q, a, b}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Sig{q, a, b})), Li.lin([Pl.Term.units(a), Pl.Term.units(b)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, {==}, {==}))
    case Bk.Term.Eql{+a, +b, +T}:
      one.up(C.Term.words(Bk.Term.Eql{a, b, T}), Nat.mul(Nu.n31(), Pl.Term.units(Bk.Term.Eql{a, b, T})), Li.lin([Pl.Term.units(a), Pl.Term.units(b), Pl.Term.units(T)], Nil{}, Li.Ex.k{8n}, Li.Ex.mul{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, {==}, {==}))
    case Bk.Term.Ref{_}:
      ({==}, {==})
    case Bk.Term.Enu{_}:
      ({==}, {==})
    case Bk.Term.Lab{_}:
      ({==}, {==})
    case Bk.Term.Efq{}:
      ({==}, {==})
    case Bk.Term.Rfl{}:
      ({==}, {==})

# The blocks of a side
# --------------------

def rev.low(bs: List<&2, Fl.Block>, +next: List<&2, Fl.Block>, -most: Nat, h: A.Lows(bs, most), g: A.Lows(next, most)) -> A.Lows(Fa.Blocks.rev(bs, next), most):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (x, y) = h
      rev.low(rest, Con{Fl.Block{f, w, n, c}, next}, most, y, (x, g))

def app.low(bs: List<&2, Fl.Block>, +next: List<&2, Fl.Block>, -most: Nat, h: A.Lows(bs, most), g: A.Lows(next, most)) -> A.Lows(List.append(&2, Fl.Block, bs, next), most):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{_, _, _, _}, +rest}:
      (x, y) = h
      (x, app.low(rest, next, most, y, g))

def blocks.low(r: Fa.Flat, -f: Nt.Fn, -n: Nat, +then: List<&2, Fl.Block>, +most: Nat, h: A.Rm(r, most, most), g: A.Lows(then, most)) -> A.Lows(Fa.Flat.blocks(r, f, n, then), most):
  match r:
    case Fa.Flat{_, +bs, _}:
      (x, y) = h
      (x, app.low(then, Fa.Blocks.rev(bs, Nil{}), most, g, rev.low(bs, Nil{}, most, y, {==})))

# two values for each argument
def zip.few(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>) -> {Nat.is_le(List.length(&2, Fl.Atom, Fa.Args.zip(ds, xs)), Nat.double(List.length(&2, Bool, ds))) == True{} : Bool}:
  match ds xs:
    case Con{_, +ds2} Con{_, +xs2}:
      zip.few(ds2, xs2)
    case Nil{} _:
      {==}
    case Con{_, +ds2} Nil{}:
      K.le.of_zero(Nat.double(1n+List.length(&2, Bool, ds2)))

# a call that gives its arguments as a list
def args.low(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, few: {Nat.is_le(List.length(&2, Bool, ds), Nu.n19()) == True{} : Bool}) -> {Nat.is_le(Fl.Code.room(Fa.Args.code(k, ds, xs, n)), Nu.n76()) == True{} : Bool}:
  +as = Fa.Args.zip(ds, xs)
  +l = List.length(&2, Fl.Atom, as)
  %Equal.sym(Nat, Fl.Code.room(Fa.Args.code(k, ds, xs, n)), Nat.add(Nat.double(l), 0n), A.list.room(as, n, p => m => Fl.Code.jump{Nt.Fn.tree(k), [p]}, 0n, +a => +i => {==})) : {Nat.is_le(_, Nu.n76()) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.double(l), 0n), Nat.double(l), K.add.zero(Nat.double(l))) : {Nat.is_le(_, Nu.n76()) == True{} : Bool}
  K.double.le(l, Nu.n38(), K.le.trans(l, Nat.double(List.length(&2, Bool, ds)), Nu.n38(), zip.few(ds, xs), K.double.le(List.length(&2, Bool, ds), Nu.n19(), few)))

def val.low(last: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, few: {Nat.is_le(List.length(&2, Bool, all), Nu.n19()) == True{} : Bool}) -> {Nat.is_le(Fl.Code.room(Fa.Val.code(last, k, i, all)), Nu.n76()) == True{} : Bool}:
  match last:
    case True{}:
      {==}
    case False{}:
      args.low(k, all, Fa.Vals.atoms(i), 1n+i, few)

def vals.low(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +few: {Nat.is_le(List.length(&2, Bool, all), Nu.n19()) == True{} : Bool}, +most: Nat, +h: {Nat.is_le(Nu.n76(), most) == True{} : Bool}) -> A.Lows(Fa.Vals.blocks(ds, k, i, all), most):
  match ds:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +c = Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)
      (K.le.trans(Fl.Code.room(c), Nu.n76(), most, val.low(Fa.Bools.is_nil(rest), k, i, all, few), h), vals.low(rest, k, 1n+i, all, few, most, h))

# the naive code of a def, and each code in it, costs at most most words
def Def.asks(d: Cd.Def, +most: Nat) -> Data:
  match d:
    case Cd.Def.fun{_, _, +c}:
      K.P2({Nat.is_le(C.Code.cost(c, False{}), most) == True{} : Bool}, A.Under(c, most))
    case Cd.Def.run{_, +c}:
      K.P2({Nat.is_le(C.Code.cost(c, False{}), most) == True{} : Bool}, A.Under(c, most))

def side.low(s: Nt.Side, d: Cd.Def, +ds: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +most: Nat, h: Def.asks(d, most), +few: {Nat.is_le(List.length(&2, Bool, ds), Nu.n19()) == True{} : Bool}, +hm: {Nat.is_le(Nu.n76(), most) == True{} : Bool}) -> A.Lows(Pl.Side.blocks(s, ns, ds, d), most):
  match s d:
    case Nt.Side.call{} Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      +c = Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)
      (K.le.trans(Fl.Code.room(c), Nu.n76(), most, args.low(k, ds, Fa.Atoms.levels(n, 0n), n, few), hm), {==})
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      (x, y) = h
      +o = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      +r = Fa.Code.flat(c, Fa.Place{o, ns}, env, 0n, Nil{}, 1n)
      blocks.low(r, Nt.Fn.call(k), 0n, Nil{}, most, A.up(r, C.Code.cost(c, False{}), most, most, A.flat.rm(c, o, ns, A.View.any{env}, 0n, Nil{}, 1n, most, y, {==}), x), {==})
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      (x, y) = h
      +o = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.loc{0n}])
      +r = Fa.Code.flat(c, Fa.Place{o, ns}, env, 1n, Nil{}, 4n)
      +six = K.le.trans(6n, Nu.n76(), most, {==}, hm)
      blocks.low(r, Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}], most,
        A.up(r, C.Code.cost(c, False{}), most, most, A.flat.rm(c, o, ns, A.View.any{env}, 1n, Nil{}, 4n, most, y, {==}), x), (six, (six, (K.le.of_zero(most), {==}))))
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      {==}
    case Nt.Side.value{} Cd.Def.fun{+k, _, _}:
      vals.low(ds, k, 0n, ds, few, most, hm)
    case Nt.Side.value{} Cd.Def.run{+k, _}:
      vals.low(ds, k, 0n, ds, few, most, hm)

# Defs
# ----

# the code of a def, after its first cut
def out.asks(o: Nv.Out, -x: Cd.Atom, -y: Cd.Atom, -z: Cd.Atom, +M: Nat, -Wt: Nat, +most: Nat, h: W.Fit(o, True{}, M, Wt, most), hm: {Nat.is_le(M, most) == True{} : Bool}) ->
  K.P2({Nat.is_le(C.Code.cost(Cd.Code.cut{[x, y, z], Nv.Out.code(o)}, False{}), most) == True{} : Bool}, A.Under(Cd.Code.cut{[x, y, z], Nv.Out.code(o)}, most)):
  match o:
    case Nv.Out{+s, +c, _, _, _}:
      (i, h2) = h
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (u, _) = h5
      (Li.lin([W.Len(s), C.Code.cost(c, True{}), M, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{1n}, Li.Ex.v{3n}, {==}, (i, (hm, {==}))), u)

def def.asks(g: Nv.Sig, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +most: Nat, +hm: {Nat.is_le(Nat.add(Nu.n128(), C.Term.words(v)), most) == True{} : Bool}) -> Def.asks(Nv.Def.code.of(g, sg, k, v), most):
  match g:
    case Nv.Sig.fun{_}:
      +ds = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
      +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds)
      +w = C.Term.words(v)
      +M = Nat.add(w, Nu.n27())
      out.asks(o, Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}, M, w, most, K.p2.fst(W.Fit(o, True{}, M, w, most), W.Front(ds, o, M), W.term.fit(sg, v, Nil{}, Some{k}, None{}, ds, most, hm)), Li.lin([w, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n128()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n27()}}, Li.Ex.v{1n}, {==}, (hm, {==})))
    case Nv.Sig.run{}:
      +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
      +w = C.Term.words(v)
      +M = Nat.add(w, Nu.n27())
      out.asks(o, Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}, M, w, most, K.p2.fst(W.Fit(o, True{}, M, w, most), W.Front(Nil{}, o, M), W.term.fit(sg, v, Nil{}, Some{k}, None{}, Nil{}, most, hm)), Li.lin([w, most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n128()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n27()}}, Li.Ex.v{1n}, {==}, (hm, {==})))

# each block of the def d asks for at most 128 words more than the words of its term
def plain.low(+s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, d: Bk.Def, +most: Nat, +hm: {Nat.is_le(Nat.add(Nu.n128(), C.Term.words(Pl.Def.term(d))), most) == True{} : Bool}) -> A.Lows(Pl.Plain.blocks(s, sg, ns, d), most):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +takes = Nv.Term.is_fun(v)
      +g = Nv.Sig.of(takes, Nv.Term.arity(v))
      side.low(s, Nv.Def.code.of(g, sg, k, v), Fc.Def.args(takes, v), ns, most, def.asks(g, sg, k, v, most, hm), S.args.few(takes, v), Li.lin([C.Term.words(v), most], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n128()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.k{Nu.n76()}, Li.Ex.v{1n}, {==}, (hm, {==})))

# The law room
# ------------

def blocks.room(bs: List<&2, Fl.Block>, +most: Nat, h: A.Lows(bs, most)) -> {Nat.is_le(Fs.Blocks.room(bs), most) == True{} : Bool}:
  match bs:
    case Nil{}:
      K.le.of_zero(most)
    case Con{Fl.Block{_, _, _, +c}, +rest}:
      (x, y) = h
      A.max.le(Fl.Code.room(c), Fs.Blocks.room(rest), most, x, blocks.room(rest, most, y))

def bound.le(d: Bk.Def) -> {Nat.is_le(Nat.add(Nu.n128(), C.Term.words(Pl.Def.term(d))), Pl.Room.bound(d)) == True{} : Bool}:
  match d:
    case Bk.Def{+k, +T, +v, _}:
      +p = U32.to_nat(4096)
      +n = Pg.Form.size.name(k)
      Li.lin([p, C.Term.words(v), Pg.Form.size.term(v), n, Pg.Form.size.term(T)], [Li.Hy{1n, Li.Ex.k{Nu.n128()}, Li.Ex.v{0n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.mul{4n, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{Nu.n128()}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}}}}, Li.Ex.k{3n}}}}}, {==}, (N.lit.le(128, 4096, {==}), (words.form(v), {==})))

def Sp.room(s, sg, ns, d):
  +bs = Pl.Plain.blocks(s, sg, ns, d)
  blocks.room(bs, Pl.Room.bound(d), plain.low(s, sg, ns, d, Pl.Room.bound(d), bound.le(d)))

# The law fits
# ------------

# n words, then the rest
def part.l(+n: Nat, +r: Nat, +m: Nat, h: {Nat.is_le(Nat.add(n, r), m) == True{} : Bool}) -> {Nat.is_le(n, m) == True{} : Bool}:
  K.le.trans(n, Nat.add(n, r), m, K.le.add(n, r), h)

def part.r(n: Nat, +r: Nat, m: Nat, h: {Nat.is_le(Nat.add(n, r), m) == True{} : Bool}) -> {Nat.is_le(r, Nat.sub(m, n)) == True{} : Bool}:
  match n m:
    case 0n +m0:
      %Equal.sym(Nat, Nat.sub(m0, 0n), m0, K.sub.zero(m0)) : {Nat.is_le(r, _) == True{} : Bool}
      h
    case 1n+(+p) 1n+(+q):
      part.r(p, r, q, h)
    case 1n+(+p) 0n:
      K.ff({Nat.is_le(r, Nat.sub(0n, 1n+p)) == True{} : Bool}, h)

def max.l(+a: Nat, +b: Nat, +m: Nat, h: {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}) -> {Nat.is_le(a, m) == True{} : Bool}:
  K.le.trans(a, Nat.max(a, b), m, A.max.l(a, b), h)

def max.r(+a: Nat, +b: Nat, +m: Nat, h: {Nat.is_le(Nat.max(a, b), m) == True{} : Bool}) -> {Nat.is_le(b, m) == True{} : Bool}:
  K.le.trans(b, Nat.max(a, b), m, A.max.r(a, b), h)

# an instruction that passes its test ok and asks for n words, and then the code d
def step(ok: Bool, +n: Nat, -d: Fl.Code, +left: Nat, x: Ok(ok), l: {Nat.is_le(n, left) == True{} : Bool}, y: Ok(Fl.Code.fits(d, Nat.sub(left, n)))) ->
  Ok(Bool.and(Bool.and(ok, Nat.is_le(n, left)), Fl.Code.fits(d, Nat.sub(left, n)))):
  +o = {ok : Bool}
  K.and.i(Bool.and(o, Nat.is_le(n, left)), Fl.Code.fits(d, Nat.sub(left, n)), K.and.i(o, Nat.is_le(n, left), x, l), y)

def two(a: Bool, +b: Bool, -c: Bool, x: Ok(a), y: Ok(b), z: Ok(c)) -> Ok(Bool.and(Bool.and(a, b), c)):
  +o = {a : Bool}
  K.and.i(Bool.and(o, b), c, K.and.i(o, b, x, y), z)

# good code whose cells take at most left words
def code.fits(c: Fl.Code, +left: Nat, -sg: G.Sigs, -ns: Nm.Trie<Fc.Info>, h: G.Good(c, sg, ns), +r: {Nat.is_le(Fl.Code.room(c), left) == True{} : Bool}) -> Ok(Fl.Code.fits(c, left)):
  match c:
    case Fl.Code.op{+o, +d}:
      (x, y) = h
      +n = Fl.Op.room(o)
      step(Fl.Op.fits(o), n, d, left, x, part.l(n, Fl.Code.room(d), left, r), code.fits(d, Nat.sub(left, n), sg, ns, y, part.r(n, Fl.Code.room(d), left, r)))
    case Fl.Code.push{_, +as, +d}:
      (x, y) = h
      +n = Fl.Frame.room(as)
      step(Fl.Atoms.hold(as, 2n), n, d, left, x, part.l(n, Fl.Code.room(d), left, r), code.fits(d, Nat.sub(left, n), sg, ns, y, part.r(n, Fl.Code.room(d), left, r)))
    case Fl.Code.open{+a, +d}:
      (x, y) = h
      K.and.i(Fl.Atom.fits(a), Fl.Code.fits(d, left), x, code.fits(d, left, sg, ns, y, r))
    case Fl.Code.split{_, +a, +d}:
      (x, y) = h
      +n = Fl.Split.room()
      step(Fl.Atom.fits(a), n, d, left, x, part.l(n, Fl.Code.room(d), left, r), code.fits(d, Nat.sub(left, n), sg, ns, y, part.r(n, Fl.Code.room(d), left, r)))
    case Fl.Code.unpair{+a, +d}:
      (x, y) = h
      +n = Fl.Split.room()
      step(Fl.Atom.fits(a), n, d, left, x, part.l(n, Fl.Code.room(d), left, r), code.fits(d, Nat.sub(left, n), sg, ns, y, part.r(n, Fl.Code.room(d), left, r)))
    case Fl.Code.pair{_, +a, +d}:
      (x, y) = h
      K.and.i(Fl.Atom.fits(a), Fl.Code.fits(d, left), x, code.fits(d, left, sg, ns, y, r))
    case Fl.Code.data{+a, +d}:
      (x, y) = h
      K.and.i(Fl.Atom.fits(a), Fl.Code.fits(d, left), x, code.fits(d, left, sg, ns, y, r))
    case Fl.Code.rfl{+a, +d}:
      (x, y) = h
      K.and.i(Fl.Atom.fits(a), Fl.Code.fits(d, left), x, code.fits(d, left, sg, ns, y, r))
    case Fl.Code.norm{+a, +d}:
      (x, y) = h
      +n = Fl.Norm.room()
      step(Fl.Atom.fits(a), n, d, left, x, part.l(n, Fl.Code.room(d), left, r), code.fits(d, Nat.sub(left, n), sg, ns, y, part.r(n, Fl.Code.room(d), left, r)))
    case Fl.Code.mat{+a, _, +d, +e}:
      (x, y) = h
      (z, w) = y
      two(Fl.Atom.fits(a), Fl.Code.fits(d, left), Fl.Code.fits(e, left), x, code.fits(d, left, sg, ns, z, max.l(Fl.Code.room(d), Fl.Code.room(e), left, r)), code.fits(e, left, sg, ns, w, max.r(Fl.Code.room(d), Fl.Code.room(e), left, r)))
    case Fl.Code.more{+a, +d, +e}:
      (x, y) = h
      (z, w) = y
      two(Fl.Atom.fits(a), Fl.Code.fits(d, left), Fl.Code.fits(e, left), x, code.fits(d, left, sg, ns, z, max.l(Fl.Code.room(d), Fl.Code.room(e), left, r)), code.fits(e, left, sg, ns, w, max.r(Fl.Code.room(d), Fl.Code.room(e), left, r)))
    case Fl.Code.arm{+a, +j, +i, +d, +e, +f}:
      (x, y) = h
      (z, w) = y
      (v, u) = w
      +n = Fl.Arm.room(j, i)
      +p = Nat.add(n, Fl.Code.room(d))
      +q = Nat.max(Fl.Code.room(e), Fl.Code.room(f))
      +one = max.l(p, q, left, r)
      +l = max.r(p, q, left, r)
      +s = Bool.and(Bool.and(Fl.Atom.fits(a), Nat.is_le(n, left)), Fl.Code.fits(d, Nat.sub(left, n)))
      K.and.i(Bool.and(s, Fl.Code.fits(e, left)), Fl.Code.fits(f, left),
        K.and.i(s, Fl.Code.fits(e, left), step(Fl.Atom.fits(a), n, d, left, x, part.l(n, Fl.Code.room(d), left, one), code.fits(d, Nat.sub(left, n), sg, ns, z, part.r(n, Fl.Code.room(d), left, one))),
          code.fits(e, left, sg, ns, v, max.l(Fl.Code.room(e), Fl.Code.room(f), left, l))),
        code.fits(f, left, sg, ns, u, max.r(Fl.Code.room(e), Fl.Code.room(f), left, l)))
    case Fl.Code.num{+t, +a, +d, +e}:
      K.ff(Ok(Fl.Code.fits(Fl.Code.num{t, a, d, e}, left)), h)
    case Fl.Code.test{+t, +a, +b, +d, +e}:
      K.ff(Ok(Fl.Code.fits(Fl.Code.test{t, a, b, d, e}, left)), h)
    case Fl.Code.len{+za, +zx, +zy}:
      K.ff(Ok(Fl.Code.fits(Fl.Code.len{za, zx, zy}, left)), h)
    case Fl.Code.at{+za, +zv, +zi, +zx, +zy}:
      K.ff(Ok(Fl.Code.fits(Fl.Code.at{za, zv, zi, zx, zy}, left)), h)
    case Fl.Code.put{+za, +zv, +zi, +zw, +zx, +zy}:
      K.ff(Ok(Fl.Code.fits(Fl.Code.put{za, zv, zi, zw, zx, zy}, left)), h)
    case Fl.Code.ret{_}:
      h
    case Fl.Code.eval{_}:
      h
    case Fl.Code.app{_, +f, +x}:
      (y, z) = h
      K.and.i(Fl.Atom.fits(f), Fl.Atom.fits(x), y, z)
    case Fl.Code.apply{_, +f, +x}:
      (y, z) = h
      K.and.i(Fl.Atom.fits(f), Fl.Atom.fits(x), y, z)
    case Fl.Code.min{+f, +x}:
      (y, z) = h
      K.and.i(Fl.Atom.fits(f), Fl.Atom.fits(x), y, z)
    case Fl.Code.jump{_, _}:
      (y, _) = h
      y
    case Fl.Code.stuck{}:
      {==}

def blocks.fit(bs: List<&2, Fl.Block>, +most: U32, -sg: G.Sigs, -ns: Nm.Trie<Fc.Info>, h: G.Goods(bs, sg, ns), r: A.Lows(bs, U32.to_nat(most))) -> Ok(Pl.Blocks.fit(bs, most)):
  match bs:
    case Nil{}:
      {==}
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (h1, h2) = h
      (x, y) = h1
      (r1, r2) = r
      +l = U32.to_nat(most)
      K.and.i(Fl.Block.fits(Fl.Block{f, w, n, c}, most), Pl.Blocks.fit(rest, most), K.and.i(Fl.Way.fits(w, n), Fl.Code.fits(c, l), x, code.fits(c, l, sg, ns, y, r1)), blocks.fit(rest, most, sg, ns, h2, r2))

# (Its sum is written like the one of most.sum: the checker does not have to open b.)
def lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n, a), b) == True{} : Bool}:
  match a b:
    case 0n 1n+(+q):
      K.le.of_zero(q)
    case 1n+(+p) 1n+(+q):
      lt.le(p, q, h)
    case 0n 0n:
      K.ff({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 1n+(+p) 0n:
      K.ff({Nat.is_le(2n+p, 0n) == True{} : Bool}, h)

# Twice the number a. The checker cannot count to such numbers, so it adds the words
def twice(+a: U32, +b: U32, h: {H.carry(a, a) == False{} : Bool}, e: {U32.add(a, a) == b : U32}) -> {Nat.add(U32.to_nat(a), U32.to_nat(a)) == U32.to_nat(b) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(a)), U32.to_nat(U32.add(a, a)), U32.to_nat(b), N.lit.add(a, a, h), Equal.cong(U32, Nat, u => U32.to_nat(u), U32.add(a, a), b, e))

def most.sum(+w: Nat, +u: Nat, +n: Nat, +n1: Nat, +n2: Nat, +n3: Nat, +n4: Nat, +n5: Nat, h: {Nat.is_le(w, Nat.mul(Nu.n31(), u)) == True{} : Bool}, g: {Nat.is_le(Nat.add(1n, u), n) == True{} : Bool}, f: {Nat.is_le(Nu.n128(), n) == True{} : Bool},
  e1: {Nat.add(n, n) == n1 : Nat}, e2: {Nat.add(n1, n1) == n2 : Nat}, e3: {Nat.add(n2, n2) == n3 : Nat}, e4: {Nat.add(n3, n3) == n4 : Nat}, e5: {Nat.add(n4, n4) == n5 : Nat}) -> {Nat.is_le(Nat.add(Nu.n128(), w), n5) == True{} : Bool}:
  %e5 : {Nat.is_le(Nat.add(Nu.n128(), w), _) == True{} : Bool}
  %e4 : {Nat.is_le(Nat.add(Nu.n128(), w), Nat.add(_, _)) == True{} : Bool}
  %e3 : {Nat.is_le(Nat.add(Nu.n128(), w), Nat.add(Nat.add(_, _), Nat.add(_, _))) == True{} : Bool}
  %e2 : {Nat.is_le(Nat.add(Nu.n128(), w), Nat.add(Nat.add(Nat.add(_, _), Nat.add(_, _)), Nat.add(Nat.add(_, _), Nat.add(_, _)))) == True{} : Bool}
  %e1 : {Nat.is_le(Nat.add(Nu.n128(), w), Nat.add(Nat.add(Nat.add(Nat.add(_, _), Nat.add(_, _)), Nat.add(Nat.add(_, _), Nat.add(_, _))), Nat.add(Nat.add(Nat.add(_, _), Nat.add(_, _)), Nat.add(Nat.add(_, _), Nat.add(_, _))))) == True{} : Bool}
  Li.lin([w, u, n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n31(), Li.Ex.v{1n}}}, Li.Hy{Nu.n31(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.k{Nu.n128()}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.k{Nu.n128()}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}}}}, {==}, (h, (g, (f, {==}))))

# 128 words more than the words of a term of fewer than 2^25 units are at most 2^30
def most.le(+w: Nat, +u: Nat, h: {Nat.is_le(w, Nat.mul(Nu.n31(), u)) == True{} : Bool}, small: {Nat.is_lt(u, U32.to_nat(33554432)) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nu.n128(), w), U32.to_nat(Fs.Room.most())) == True{} : Bool}:
  most.sum(w, u, U32.to_nat(33554432), U32.to_nat(67108864), U32.to_nat(134217728), U32.to_nat(268435456), U32.to_nat(536870912), U32.to_nat(Fs.Room.most()), h, lt.le(u, U32.to_nat(33554432), small), N.lit.le(128, 33554432, {==}),
    twice(33554432, 67108864, {==}, {==}), twice(67108864, 134217728, {==}, {==}), twice(134217728, 268435456, {==}, {==}), twice(268435456, 536870912, {==}, {==}), twice(536870912, Fs.Room.most(), {==}, {==}))

def Sp.fits(s, sg, ns, d, small):
  +bs = Pl.Plain.blocks(s, sg, ns, d)
  +t = Pl.Def.term(d)
  blocks.fit(bs, Fs.Room.most(), G.Sigs{True{}, sg}, ns, S.plain.goods(s, sg, ns, d), plain.low(s, sg, ns, d, U32.to_nat(Fs.Room.most()), most.le(C.Term.words(t), Pl.Term.units(t), units.fst(t, words.units(t)), small)))
