import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../spec.bend as D
import ../solver_laws.bend as Lw
import ./sealed.bend as Se
import ./seal_fill.bend as Sq
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Theory/proofs/weak_view.bend as Wv
import ../../../Theory/proofs/part_book.bend as Pb

# What a part runs, it runs in the book with the other defs filled
# ===============================================================
#
# A term that names only defs of the names ks, in a book whose defs of ks name only defs of ks, steps in the same way
# when the other defs are filled (part_fill.bend): a step unfolds only defs that the term names, and what it steps to
# names only defs of ks again.

# the defs of the names ks name only defs of ks
def Closed(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  {Lw.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}

# t names only defs of ks
def In(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  {Lw.Term.within(t, ks) == True{} : Bool}

# Names under a substitution
# --------------------------

# each term of e names only defs of ks
def Terms.within(e: List<&2, Bk.Term>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.and(Lw.Term.within(x, ks), Terms.within(rest, ks))

def shift_in(t: Bk.Term, +d: Nat, +c: Nat, +ks: List<&2, List<&2, Word(8n)>>, +w0: In(t, ks)) -> In(Ev.Term.shift(t, d, c), ks):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      w0
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Lw.Term.within(Ev.Term.shift(x, d, c), ks), Lw.Term.within(Ev.Term.shift(T, d, c), ks), shift_in(x, d, c, ks, K.and.l(Lw.Term.within(x, ks), Lw.Term.within(T, ks), w0)), shift_in(T, d, c, ks, K.and.r(Lw.Term.within(x, ks), Lw.Term.within(T, ks), w0)))
    case Bk.Term.Let{+q, +v, +f}:
      K.and.i(Lw.Term.within(Ev.Term.shift(v, d, c), ks), Lw.Term.within(Ev.Term.shift(f, d, 1n+c), ks), shift_in(v, d, c, ks, K.and.l(Lw.Term.within(v, ks), Lw.Term.within(f, ks), w0)), shift_in(f, d, 1n+c, ks, K.and.r(Lw.Term.within(v, ks), Lw.Term.within(f, ks), w0)))
    case Bk.Term.Typ{+q}:
      shift_in(q, d, c, ks, w0)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Lw.Term.within(Ev.Term.shift(a, d, c), ks), Lw.Term.within(Ev.Term.shift(b, d, c), ks), shift_in(a, d, c, ks, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0)), shift_in(b, d, c, ks, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0)))
    case Bk.Term.All{+q, +A, +B}:
      K.and.i(Lw.Term.within(Ev.Term.shift(A, d, c), ks), Lw.Term.within(Ev.Term.shift(B, d, 1n+c), ks), shift_in(A, d, c, ks, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0)), shift_in(B, d, 1n+c, ks, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0)))
    case Bk.Term.Lam{+q, +f}:
      shift_in(f, d, 1n+c, ks, w0)
    case Bk.Term.App{+q, +f, +x}:
      K.and.i(Lw.Term.within(Ev.Term.shift(f, d, c), ks), Lw.Term.within(Ev.Term.shift(x, d, c), ks), shift_in(f, d, c, ks, K.and.l(Lw.Term.within(f, ks), Lw.Term.within(x, ks), w0)), shift_in(x, d, c, ks, K.and.r(Lw.Term.within(f, ks), Lw.Term.within(x, ks), w0)))
    case Bk.Term.Sig{+q, +A, +B}:
      K.and.i(Lw.Term.within(Ev.Term.shift(A, d, c), ks), Lw.Term.within(Ev.Term.shift(B, d, 1n+c), ks), shift_in(A, d, c, ks, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0)), shift_in(B, d, 1n+c, ks, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0)))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Lw.Term.within(Ev.Term.shift(a, d, c), ks), Lw.Term.within(Ev.Term.shift(b, d, c), ks), shift_in(a, d, c, ks, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0)), shift_in(b, d, c, ks, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0)))
    case Bk.Term.Prj{+h}:
      shift_in(h, d, c, ks, w0)
    case Bk.Term.Mat{+k, +h, +m}:
      K.and.i(Lw.Term.within(Ev.Term.shift(h, d, c), ks), Lw.Term.within(Ev.Term.shift(m, d, c), ks), shift_in(h, d, c, ks, K.and.l(Lw.Term.within(h, ks), Lw.Term.within(m, ks), w0)), shift_in(m, d, c, ks, K.and.r(Lw.Term.within(h, ks), Lw.Term.within(m, ks), w0)))
    case Bk.Term.Eql{+a, +b, +T}:
      K.and.i(Bool.and(Lw.Term.within(Ev.Term.shift(a, d, c), ks), Lw.Term.within(Ev.Term.shift(b, d, c), ks)), Lw.Term.within(Ev.Term.shift(T, d, c), ks), K.and.i(Lw.Term.within(Ev.Term.shift(a, d, c), ks), Lw.Term.within(Ev.Term.shift(b, d, c), ks), shift_in(a, d, c, ks, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), w0))), shift_in(b, d, c, ks, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), w0)))), shift_in(T, d, c, ks, K.and.r(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), w0)))
    case Bk.Term.Rwt{+r, +P, +f}:
      K.and.i(Bool.and(Lw.Term.within(Ev.Term.shift(r, d, c), ks), Lw.Term.within(Ev.Term.shift(P, d, 2n+c), ks)), Lw.Term.within(Ev.Term.shift(f, d, c), ks), K.and.i(Lw.Term.within(Ev.Term.shift(r, d, c), ks), Lw.Term.within(Ev.Term.shift(P, d, 2n+c), ks), shift_in(r, d, c, ks, K.and.l(Lw.Term.within(r, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(r, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), w0))), shift_in(P, d, 2n+c, ks, K.and.r(Lw.Term.within(r, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(r, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), w0)))), shift_in(f, d, c, ks, K.and.r(Bool.and(Lw.Term.within(r, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), w0)))
    case Bk.Term.Enu{ks2}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def sub_in(e: List<&2, Bk.Term>, +i: Nat, +ks: List<&2, List<&2, Word(8n)>>, +he: {Terms.within(e, ks) == True{} : Bool}) -> In(Ev.Env.sub(e, i), ks):
  match e i:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      K.and.l(Lw.Term.within(x, ks), Terms.within(rest, ks), he)
    case Con{+x, +rest} 1n+(+j):
      sub_in(rest, j, ks, K.and.r(Lw.Term.within(x, ks), Terms.within(rest, ks), he))

def lift_at_in(b: Bool, -i: Nat, -v: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>, hv: In(v, ks)) -> In(Ev.Term.lift.at(b, i, v), ks):
  match b:
    case True{}:
      {==}
    case False{}:
      hv

def lift_in(+e: List<&2, Bk.Term>, d: Nat, +i: Nat, +ks: List<&2, List<&2, Word(8n)>>, +he: {Terms.within(e, ks) == True{} : Bool}) -> In(Ev.Term.lift(e, d, i), ks):
  match d:
    case 0n:
      sub_in(e, i, ks, he)
    case 1n+(+p):
      lift_at_in(Nat.is_lt(i, 1n+p), i, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n), ks, shift_in(Ev.Env.sub(e, Nat.sub(i, 1n+p)), 1n+p, 0n, ks, sub_in(e, Nat.sub(i, 1n+p), ks, he)))

# a substitution of terms that name only defs of ks keeps that
def subst_in(t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +ks: List<&2, List<&2, Word(8n)>>, +w0: In(t, ks), +he: {Terms.within(e, ks) == True{} : Bool}) -> In(Ev.Term.subst(t, e, d), ks):
  match t:
    case Bk.Term.Var{+i}:
      lift_in(e, d, i, ks, he)
    case Bk.Term.Ref{_}:
      w0
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Lw.Term.within(Ev.Term.subst(x, e, d), ks), Lw.Term.within(Ev.Term.subst(T, e, d), ks), subst_in(x, e, d, ks, K.and.l(Lw.Term.within(x, ks), Lw.Term.within(T, ks), w0), he), subst_in(T, e, d, ks, K.and.r(Lw.Term.within(x, ks), Lw.Term.within(T, ks), w0), he))
    case Bk.Term.Let{+q, +v, +f}:
      K.and.i(Lw.Term.within(Ev.Term.subst(v, e, d), ks), Lw.Term.within(Ev.Term.subst(f, e, 1n+d), ks), subst_in(v, e, d, ks, K.and.l(Lw.Term.within(v, ks), Lw.Term.within(f, ks), w0), he), subst_in(f, e, 1n+d, ks, K.and.r(Lw.Term.within(v, ks), Lw.Term.within(f, ks), w0), he))
    case Bk.Term.Typ{+q}:
      subst_in(q, e, d, ks, w0, he)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Lw.Term.within(Ev.Term.subst(a, e, d), ks), Lw.Term.within(Ev.Term.subst(b, e, d), ks), subst_in(a, e, d, ks, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0), he), subst_in(b, e, d, ks, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0), he))
    case Bk.Term.All{+q, +A, +B}:
      K.and.i(Lw.Term.within(Ev.Term.subst(A, e, d), ks), Lw.Term.within(Ev.Term.subst(B, e, 1n+d), ks), subst_in(A, e, d, ks, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0), he), subst_in(B, e, 1n+d, ks, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0), he))
    case Bk.Term.Lam{+q, +f}:
      subst_in(f, e, 1n+d, ks, w0, he)
    case Bk.Term.App{+q, +f, +x}:
      K.and.i(Lw.Term.within(Ev.Term.subst(f, e, d), ks), Lw.Term.within(Ev.Term.subst(x, e, d), ks), subst_in(f, e, d, ks, K.and.l(Lw.Term.within(f, ks), Lw.Term.within(x, ks), w0), he), subst_in(x, e, d, ks, K.and.r(Lw.Term.within(f, ks), Lw.Term.within(x, ks), w0), he))
    case Bk.Term.Sig{+q, +A, +B}:
      K.and.i(Lw.Term.within(Ev.Term.subst(A, e, d), ks), Lw.Term.within(Ev.Term.subst(B, e, 1n+d), ks), subst_in(A, e, d, ks, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0), he), subst_in(B, e, 1n+d, ks, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), w0), he))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Lw.Term.within(Ev.Term.subst(a, e, d), ks), Lw.Term.within(Ev.Term.subst(b, e, d), ks), subst_in(a, e, d, ks, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0), he), subst_in(b, e, d, ks, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), w0), he))
    case Bk.Term.Prj{+h}:
      subst_in(h, e, d, ks, w0, he)
    case Bk.Term.Mat{+k, +h, +m}:
      K.and.i(Lw.Term.within(Ev.Term.subst(h, e, d), ks), Lw.Term.within(Ev.Term.subst(m, e, d), ks), subst_in(h, e, d, ks, K.and.l(Lw.Term.within(h, ks), Lw.Term.within(m, ks), w0), he), subst_in(m, e, d, ks, K.and.r(Lw.Term.within(h, ks), Lw.Term.within(m, ks), w0), he))
    case Bk.Term.Eql{+a, +b, +T}:
      K.and.i(Bool.and(Lw.Term.within(Ev.Term.subst(a, e, d), ks), Lw.Term.within(Ev.Term.subst(b, e, d), ks)), Lw.Term.within(Ev.Term.subst(T, e, d), ks), K.and.i(Lw.Term.within(Ev.Term.subst(a, e, d), ks), Lw.Term.within(Ev.Term.subst(b, e, d), ks), subst_in(a, e, d, ks, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), w0)), he), subst_in(b, e, d, ks, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), w0)), he)), subst_in(T, e, d, ks, K.and.r(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), w0), he))
    case Bk.Term.Rwt{+r, +P, +f}:
      K.and.i(Bool.and(Lw.Term.within(Ev.Term.subst(r, e, d), ks), Lw.Term.within(Ev.Term.subst(P, e, 2n+d), ks)), Lw.Term.within(Ev.Term.subst(f, e, d), ks), K.and.i(Lw.Term.within(Ev.Term.subst(r, e, d), ks), Lw.Term.within(Ev.Term.subst(P, e, 2n+d), ks), subst_in(r, e, d, ks, K.and.l(Lw.Term.within(r, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(r, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), w0)), he), subst_in(P, e, 2n+d, ks, K.and.r(Lw.Term.within(r, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(r, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), w0)), he)), subst_in(f, e, d, ks, K.and.r(Bool.and(Lw.Term.within(r, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), w0), he))
    case Bk.Term.Enu{ks2}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

def inst_in(+f: Bk.Term, +v: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +hf: In(f, ks), +hv: In(v, ks)) -> In(Ev.Term.inst(f, v), ks):
  subst_in(f, Con{v, Nil{}}, 0n, ks, hf, K.and.i(Lw.Term.within(v, ks), True{}, hv, {==}))

def pick_in(a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, +a: Bk.Term, +b: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +ha: In(a, ks), +hb: In(b, ks)) -> In(Th.Term.qmin.pick(a2, b2, a0, b0, both1, a, b), ks):
  match a2 b2 a0 b0 both1:
    case True{} _ _ _ _:
      hb
    case False{} True{} _ _ _:
      ha
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      K.and.i(Lw.Term.within(a, ks), Lw.Term.within(b, ks), ha, hb)

def qmin_in(+a: Bk.Term, +b: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +ha: In(a, ks), +hb: In(b, ks)) -> In(Th.Term.qmin(a, b), ks):
  pick_in(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}),
    Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b, ks, ha, hb)

# A step
# ------

# what a step gives names only defs of ks
def within_step(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, +ht: In(t, ks)) -> In(u, ks):
  match p:
    case MP.Step.var{+i, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      {==}
    case MP.Step.ref{+k, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
    case MP.Step.ann{+x, +x2, +T, +T2, +px, +pT, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Ann{x, T}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(x2, ks), Lw.Term.within(T2, ks), within_step(ds, ks, hw, x, x2, px, K.and.l(Lw.Term.within(x, ks), Lw.Term.within(T, ks), h0)), within_step(ds, ks, hw, T, T2, pT, K.and.r(Lw.Term.within(x, ks), Lw.Term.within(T, ks), h0)))
    case MP.Step.lett{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Let{q, v, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(v2, ks), Lw.Term.within(f2, ks), within_step(ds, ks, hw, v, v2, pv, K.and.l(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)), within_step(ds, ks, hw, f, f2, pf, K.and.r(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)))
    case MP.Step.typ{+q, +q2, +pq, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Typ{q}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      within_step(ds, ks, hw, q, q2, pq, h0)
    case MP.Step.min{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Min{a, b}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(a2, ks), Lw.Term.within(b2, ks), within_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), within_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)))
    case MP.Step.all{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.All{q, A, B}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(A2, ks), Lw.Term.within(B2, ks), within_step(ds, ks, hw, A, A2, pA, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)), within_step(ds, ks, hw, B, B2, pB, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)))
    case MP.Step.lam{+q, +p, +f, +f2, +pf, +ep, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Lam{q, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{p, f2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      within_step(ds, ks, hw, f, f2, pf, h0)
    case MP.Step.app{+q, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, f, x}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(f2, ks), Lw.Term.within(x2, ks), within_step(ds, ks, hw, f, f2, pf, K.and.l(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)), within_step(ds, ks, hw, x, x2, px, K.and.r(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)))
    case MP.Step.sig{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Sig{q, A, B}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(A2, ks), Lw.Term.within(B2, ks), within_step(ds, ks, hw, A, A2, pA, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)), within_step(ds, ks, hw, B, B2, pB, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)))
    case MP.Step.tup{+q, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Tup{q, a, b}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(a2, ks), Lw.Term.within(b2, ks), within_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), within_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)))
    case MP.Step.prj{+h, +h2, +ph, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Prj{h}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      within_step(ds, ks, hw, h, h2, ph, h0)
    case MP.Step.enu{+ks2, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      {==}
    case MP.Step.lab{+k, +et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      {==}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, +ph, +pm, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Mat{k, h, m}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(h2, ks), Lw.Term.within(m2, ks), within_step(ds, ks, hw, h, h2, ph, K.and.l(Lw.Term.within(h, ks), Lw.Term.within(m, ks), h0)), within_step(ds, ks, hw, m, m2, pm, K.and.r(Lw.Term.within(h, ks), Lw.Term.within(m, ks), h0)))
    case MP.Step.efq{+et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      {==}
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, +pa, +pb, +pT, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Eql{a, b, T}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Bool.and(Lw.Term.within(a2, ks), Lw.Term.within(b2, ks)), Lw.Term.within(T2, ks), K.and.i(Lw.Term.within(a2, ks), Lw.Term.within(b2, ks), within_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), h0))), within_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), h0)))), within_step(ds, ks, hw, T, T2, pT, K.and.r(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), h0)))
    case MP.Step.rfl{+et, +eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      {==}
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, +pe, +pP, +pf, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Rwt{e, P, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Bool.and(Lw.Term.within(e2, ks), Lw.Term.within(P2, ks)), Lw.Term.within(f2, ks), K.and.i(Lw.Term.within(e2, ks), Lw.Term.within(P2, ks), within_step(ds, ks, hw, e, e2, pe, K.and.l(Lw.Term.within(e, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(e, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0))), within_step(ds, ks, hw, P, P2, pP, K.and.r(Lw.Term.within(e, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(e, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0)))), within_step(ds, ks, hw, f, f2, pf, K.and.r(Bool.and(Lw.Term.within(e, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0)))
    case MP.Step.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      +hk : {Th.Names.has(ks, k) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      +hg : {Wv.In(Ev.Book.get(ds, k), ks) == True{} : Bool} = (%Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Pb.get_keep(ds, ks, k, hk)) : {Wv.In(_, ks) == True{} : Bool}; Wv.in_get(D.Defs.keep(ds, ks), ks, k, hw))
      K.and.r(Lw.Term.within(T, ks), Lw.Term.within(u, ks), (%eg : {Wv.In(_, ks) == True{} : Bool}; hg))
    case MP.Step.unann{+x, +T, +px, +et}:
      +h0 : {Lw.Term.within(Bk.Term.Ann{x, T}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      within_step(ds, ks, hw, x, u, px, K.and.l(Lw.Term.within(x, ks), Lw.Term.within(T, ks), h0))
    case MP.Step.unlet{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Let{q, v, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      inst_in(f2, v2, ks, within_step(ds, ks, hw, f, f2, pf, K.and.r(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)), within_step(ds, ks, hw, v, v2, pv, K.and.l(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)))
    case MP.Step.beta{+q, +p, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      inst_in(f2, x2, ks, within_step(ds, ks, hw, f, f2, pf, K.and.l(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)), within_step(ds, ks, hw, x, x2, px, K.and.r(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)))
    case MP.Step.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, +ph, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Bool.and(Lw.Term.within(h2, ks), Lw.Term.within(a2, ks)), Lw.Term.within(b2, ks), K.and.i(Lw.Term.within(h2, ks), Lw.Term.within(a2, ks), within_step(ds, ks, hw, h, h2, ph, K.and.l(Lw.Term.within(h, ks), Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), h0)), within_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.r(Lw.Term.within(h, ks), Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), h0)))), within_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.r(Lw.Term.within(h, ks), Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), h0))))
    case MP.Step.hit{+q, +k, +h, +m, +ph, +et}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      within_step(ds, ks, hw, h, u, ph, K.and.l(Lw.Term.within(h, ks), Lw.Term.within(m, ks), K.and.l(Bool.and(Lw.Term.within(h, ks), Lw.Term.within(m, ks)), True{}, h0)))
    case MP.Step.miss{+q, +j, +k, +h, +m, +m2, +pm, +ne, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      K.and.i(Lw.Term.within(m2, ks), True{}, within_step(ds, ks, hw, m, m2, pm, K.and.r(Lw.Term.within(h, ks), Lw.Term.within(m, ks), K.and.l(Bool.and(Lw.Term.within(h, ks), Lw.Term.within(m, ks)), True{}, h0))), {==})
    case MP.Step.cast{+P, +f, +pf, +et}:
      +h0 : {Lw.Term.within(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      within_step(ds, ks, hw, f, u, pf, K.and.r(Bool.and(True{}, Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0))
    case MP.Step.meet{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Min{a, b}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : {Lw.Term.within(_, ks) == True{} : Bool}
      qmin_in(a2, b2, ks, within_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), within_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)))

# the step is one in the book with the other defs filled: it unfolds only defs of ks
def filled_step(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, +ht: In(t, ks)) -> MP.Step<Pf.filled(ds, ks), t, u>:
  match p:
    case MP.Step.var{+i, +et, +eu}:
      MP.Step.var{i, et, eu}
    case MP.Step.ref{+k, +et, +eu}:
      MP.Step.ref{k, et, eu}
    case MP.Step.ann{+x, +x2, +T, +T2, +px, +pT, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Ann{x, T}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.ann{x, x2, T, T2, filled_step(ds, ks, hw, x, x2, px, K.and.l(Lw.Term.within(x, ks), Lw.Term.within(T, ks), h0)), filled_step(ds, ks, hw, T, T2, pT, K.and.r(Lw.Term.within(x, ks), Lw.Term.within(T, ks), h0)), et, eu}
    case MP.Step.lett{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Let{q, v, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.lett{q, v, v2, f, f2, filled_step(ds, ks, hw, v, v2, pv, K.and.l(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)), filled_step(ds, ks, hw, f, f2, pf, K.and.r(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)), et, eu}
    case MP.Step.typ{+q, +q2, +pq, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Typ{q}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.typ{q, q2, filled_step(ds, ks, hw, q, q2, pq, h0), et, eu}
    case MP.Step.min{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Min{a, b}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.min{a, a2, b, b2, filled_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), filled_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), et, eu}
    case MP.Step.all{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.All{q, A, B}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.all{q, A, A2, B, B2, filled_step(ds, ks, hw, A, A2, pA, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)), filled_step(ds, ks, hw, B, B2, pB, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)), et, eu}
    case MP.Step.lam{+q, +p, +f, +f2, +pf, +ep, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Lam{q, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.lam{q, p, f, f2, filled_step(ds, ks, hw, f, f2, pf, h0), ep, et, eu}
    case MP.Step.app{+q, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, f, x}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.app{q, f, f2, x, x2, filled_step(ds, ks, hw, f, f2, pf, K.and.l(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)), filled_step(ds, ks, hw, x, x2, px, K.and.r(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)), et, eu}
    case MP.Step.sig{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Sig{q, A, B}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.sig{q, A, A2, B, B2, filled_step(ds, ks, hw, A, A2, pA, K.and.l(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)), filled_step(ds, ks, hw, B, B2, pB, K.and.r(Lw.Term.within(A, ks), Lw.Term.within(B, ks), h0)), et, eu}
    case MP.Step.tup{+q, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Tup{q, a, b}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.tup{q, a, a2, b, b2, filled_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), filled_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), et, eu}
    case MP.Step.prj{+h, +h2, +ph, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Prj{h}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.prj{h, h2, filled_step(ds, ks, hw, h, h2, ph, h0), et, eu}
    case MP.Step.enu{+ks2, +et, +eu}:
      MP.Step.enu{ks2, et, eu}
    case MP.Step.lab{+k, +et, +eu}:
      MP.Step.lab{k, et, eu}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, +ph, +pm, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Mat{k, h, m}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.mat{k, h, h2, m, m2, filled_step(ds, ks, hw, h, h2, ph, K.and.l(Lw.Term.within(h, ks), Lw.Term.within(m, ks), h0)), filled_step(ds, ks, hw, m, m2, pm, K.and.r(Lw.Term.within(h, ks), Lw.Term.within(m, ks), h0)), et, eu}
    case MP.Step.efq{+et, +eu}:
      MP.Step.efq{et, eu}
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, +pa, +pb, +pT, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Eql{a, b, T}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.eql{a, a2, b, b2, T, T2, filled_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), h0))), filled_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.l(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), h0))), filled_step(ds, ks, hw, T, T2, pT, K.and.r(Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), Lw.Term.within(T, ks), h0)), et, eu}
    case MP.Step.rfl{+et, +eu}:
      MP.Step.rfl{et, eu}
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, +pe, +pP, +pf, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Rwt{e, P, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.rwt{e, e2, P, P2, f, f2, filled_step(ds, ks, hw, e, e2, pe, K.and.l(Lw.Term.within(e, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(e, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0))), filled_step(ds, ks, hw, P, P2, pP, K.and.r(Lw.Term.within(e, ks), Lw.Term.within(P, ks), K.and.l(Bool.and(Lw.Term.within(e, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0))), filled_step(ds, ks, hw, f, f2, pf, K.and.r(Bool.and(Lw.Term.within(e, ks), Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0)), et, eu}
    case MP.Step.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      +hk : {Th.Names.has(ks, k) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.delta{k, n, T, o, Equal.trans(Maybe<Bk.Def>, Ev.Book.get(Pf.filled(ds, ks), k), Ev.Book.get(D.Defs.keep(ds, ks), k), Some{Bk.Def{n, T, u, o}}, Pf.get_filled(ds, ks, k), Equal.trans(Maybe<Bk.Def>, Ev.Book.get(D.Defs.keep(ds, ks), k), Ev.Book.get(ds, k), Some{Bk.Def{n, T, u, o}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Ev.Book.get(D.Defs.keep(ds, ks), k), Pb.get_keep(ds, ks, k, hk)), eg)), ec, et}
    case MP.Step.unann{+x, +T, +px, +et}:
      +h0 : {Lw.Term.within(Bk.Term.Ann{x, T}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.unann{x, T, filled_step(ds, ks, hw, x, u, px, K.and.l(Lw.Term.within(x, ks), Lw.Term.within(T, ks), h0)), et}
    case MP.Step.unlet{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Let{q, v, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.unlet{q, v, v2, f, f2, filled_step(ds, ks, hw, v, v2, pv, K.and.l(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)), filled_step(ds, ks, hw, f, f2, pf, K.and.r(Lw.Term.within(v, ks), Lw.Term.within(f, ks), h0)), et, eu}
    case MP.Step.beta{+q, +p, +f, +f2, +x, +x2, +pf, +px, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.beta{q, p, f, f2, x, x2, filled_step(ds, ks, hw, f, f2, pf, K.and.l(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)), filled_step(ds, ks, hw, x, x2, px, K.and.r(Lw.Term.within(f, ks), Lw.Term.within(x, ks), h0)), et, eu}
    case MP.Step.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, +ph, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.split{q, r, h, h2, a, a2, b, b2, filled_step(ds, ks, hw, h, h2, ph, K.and.l(Lw.Term.within(h, ks), Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), h0)), filled_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.r(Lw.Term.within(h, ks), Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), h0))), filled_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), K.and.r(Lw.Term.within(h, ks), Bool.and(Lw.Term.within(a, ks), Lw.Term.within(b, ks)), h0))), et, eu}
    case MP.Step.hit{+q, +k, +h, +m, +ph, +et}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.hit{q, k, h, m, filled_step(ds, ks, hw, h, u, ph, K.and.l(Lw.Term.within(h, ks), Lw.Term.within(m, ks), K.and.l(Bool.and(Lw.Term.within(h, ks), Lw.Term.within(m, ks)), True{}, h0))), et}
    case MP.Step.miss{+q, +j, +k, +h, +m, +m2, +pm, +ne, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.miss{q, j, k, h, m, m2, filled_step(ds, ks, hw, m, m2, pm, K.and.r(Lw.Term.within(h, ks), Lw.Term.within(m, ks), K.and.l(Bool.and(Lw.Term.within(h, ks), Lw.Term.within(m, ks)), True{}, h0))), ne, et, eu}
    case MP.Step.cast{+P, +f, +pf, +et}:
      +h0 : {Lw.Term.within(Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.cast{P, f, filled_step(ds, ks, hw, f, u, pf, K.and.r(Bool.and(True{}, Lw.Term.within(P, ks)), Lw.Term.within(f, ks), h0)), et}
    case MP.Step.meet{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      +h0 : {Lw.Term.within(Bk.Term.Min{a, b}, ks) == True{} : Bool} = (%et : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
      MP.Step.meet{a, a2, b, b2, filled_step(ds, ks, hw, a, a2, pa, K.and.l(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), filled_step(ds, ks, hw, b, b2, pb, K.and.r(Lw.Term.within(a, ks), Lw.Term.within(b, ks), h0)), et, eu}


def step_within(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, ht: In(t, ks)) -> In(u, ks):
  within_step(ds, ks, hw, t, u, p, ht)

def step_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, ht: In(t, ks)) -> MP.Step<Pf.filled(ds, ks), t, u>:
  filled_step(ds, ks, hw, t, u, p, ht)

# Runs and conversions
# --------------------

def within_run(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, +ht: In(t, ks)) -> In(u, ks):
  match p:
    case MF.Run.refl{e}:
      (%e : {Lw.Term.within(_, ks) == True{} : Bool}; ht)
    case MF.Run.step{+m, s, rest}:
      within_run(ds, ks, hw, m, u, rest, within_step(ds, ks, hw, t, m, s, ht))

def filled_run(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, +ht: In(t, ks)) -> MF.Run<Pf.filled(ds, ks), t, u>:
  match p:
    case MF.Run.refl{e}:
      MF.Run.refl{e}
    case MF.Run.step{+m, +s, rest}:
      MF.Run.step{m, filled_step(ds, ks, hw, t, m, s, ht), filled_run(ds, ks, hw, m, u, rest, within_step(ds, ks, hw, t, m, s, ht))}

def filled_conv(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +hw: Closed(ds, ks), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<ds, a, b>, ha: In(a, ks), hb: In(b, ks)) -> TD.ConvD<Pf.filled(ds, ks), a, b>:
  match c:
    case TD.ConvD{+m, pa, pb}:
      TD.ConvD{m, filled_run(ds, ks, hw, a, m, pa, ha), filled_run(ds, ks, hw, b, m, pb, hb)}

def run_within(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, ht: In(t, ks)) -> In(u, ks):
  within_run(ds, ks, hw, t, u, p, ht)

def run_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, ht: In(t, ks)) -> MF.Run<Pf.filled(ds, ks), t, u>:
  filled_run(ds, ks, hw, t, u, p, ht)

def conv_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<ds, a, b>, ha: In(a, ks), hb: In(b, ks)) -> TD.ConvD<Pf.filled(ds, ks), a, b>:
  filled_conv(ds, ks, hw, a, b, c, ha, hb)

# The same in the sealed book (sealed.bend): an opaque def of ks is its own name there
# ----------------------------------------------------------------------------------

def Dw(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  Lw.Defs.within(D.Defs.keep(ds, ks), ks)

def seal_if(b: Bool, o: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, -rest: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +eb: {Th.Names.has(ks, k) == b : Bool},
  +h: {Lw.Defs.within(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), ks) == True{} : Bool},
  ih: {Dw(rest, ks) == True{} : Bool} -> {Dw(Se.Sealed(rest), ks) == True{} : Bool}) ->
  {Lw.Defs.within(D.Defs.keep.if(b, Se.Sealed.def(o, k, T, v), D.Defs.keep(Se.Sealed(rest), ks)), ks) == True{} : Bool}:
  match b o:
    case True{} True{}:
      +a = Bool.and(Lw.Term.within(T, ks), Lw.Term.within(v, ks))
      K.and.i(Bool.and(Lw.Term.within(T, ks), Th.Names.has(ks, k)), Dw(Se.Sealed(rest), ks), K.and.i(Lw.Term.within(T, ks), Th.Names.has(ks, k), K.and.l(Lw.Term.within(T, ks), Lw.Term.within(v, ks), K.and.l(a, Dw(rest, ks), h)), eb),
        ih(K.and.r(a, Dw(rest, ks), h)))
    case True{} False{}:
      +a = Bool.and(Lw.Term.within(T, ks), Lw.Term.within(v, ks))
      K.and.i(a, Dw(Se.Sealed(rest), ks), K.and.l(a, Dw(rest, ks), h), ih(K.and.r(a, Dw(rest, ks), h)))
    case False{} _:
      ih(h)

def sealed_in(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +h: {Dw(ds, ks) == True{} : Bool}) -> {Dw(Se.Sealed(ds), ks) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, True{}}, +rest}:
      seal_if(Th.Names.has(ks, k), True{}, k, T, v, rest, ks, {==}, h, g => sealed_in(rest, ks, g))
    case Con{Bk.Def{+k, +T, +v, False{}}, +rest}:
      seal_if(Th.Names.has(ks, k), False{}, k, T, v, rest, ks, {==}, h, g => sealed_in(rest, ks, g))

def closed_sealed(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks)) -> Closed(Se.Sealed(ds), ks):
  sealed_in(ds, ks, hw)

def run_sealed_within(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<Se.Sealed(ds), t, u>, ht: In(t, ks)) -> In(u, ks):
  within_run(Se.Sealed(ds), ks, sealed_in(ds, ks, hw), t, u, p, ht)

def run_sealed_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<Se.Sealed(ds), t, u>, ht: In(t, ks)) -> MF.Run<Se.Sealed(Pf.filled(ds, ks)), t, u>:
  (%Equal.sym(List<&2, Bk.Def>, Se.Sealed(Pf.filled(ds, ks)), Pf.filled(Se.Sealed(ds), ks), Sq.seal_filled(ds, ks)) : MF.Run<_, t, u>; filled_run(Se.Sealed(ds), ks, sealed_in(ds, ks, hw), t, u, p, ht))

def conv_sealed_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<Se.Sealed(ds), a, b>, ha: In(a, ks), hb: In(b, ks)) -> TD.ConvD<Se.Sealed(Pf.filled(ds, ks)), a, b>:
  (%Equal.sym(List<&2, Bk.Def>, Se.Sealed(Pf.filled(ds, ks)), Pf.filled(Se.Sealed(ds), ks), Sq.seal_filled(ds, ks)) : TD.ConvD<_, a, b>; filled_conv(Se.Sealed(ds), ks, sealed_in(ds, ks, hw), a, b, c, ha, hb))
