# Build: a request of a found session holds pairs of Q1 (O3b, piece 5e)
# =====================================================================
#
# %do (F.Def.turn) takes a state Do{req, cont} apart and applies cont to the bytes of the answer: so cont is typed at
# All{Q1, F.Type.bytes, C}. Where F.Ask.is_type holds of the form of C (as the gate checks), the arm Do is a pair of Q1 of
# the bytes of a request and a function; two pairs that fit one type have one quantity (SameSig), so a request at C has
# pairs of Q1 where Nu.Val.ask reads, and its bytes are those of its whole (as bytes.q1 of ./whole_q1.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/impl.bend as Th
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/typed_shift.bend as TS
import ../../../Theory/proofs/typed_subst.bend as TB
import ../../../Theory/proofs/typed_open.bend as TO
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_fits.bend as RF
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_type.bend as RT
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../../Theory/proofs/swap_main.bend as SM
import ../../Naive/proofs/bytes.bend as By
import ../../Prims/proofs/kit.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../Facts/impl.bend as F
import ./whole_bytes.bend as B
import ./whole_halt.bend as Wh
import ../../../Shared/proofs/split.bend as Sz
import ./whole_q1.bend as Swhole_
import ../../Prims/proofs/terms.bend as Te
import ../../../Theory/proofs/terms.bend as Te2
import ./terms.bend as Te3

# Wholes of nf
# ------------

# the whole of nf t is nf t
# x, whose whole of nf is the label k, is that label
# x, whose whole of nf is a pair, is a pair, of parts whose wholes of nf are those of the pair
# a pair typed at a type that converts with a pair type of Q1 is of Q1, with parts at its parts
# a pair typed at T, a pair type of Q1, is of Q1
# a pair typed at a type that converts with a pair type of Q1 is fixed where its parts are
# the label a, read as the name k, which is the name j
# the field of type G, closed, after a first field f
# Words
# -----

# a word typed at a type that Sw.Word.is_type passes is read, where its whole is, unchanged
# Bytes
# -----

# bytes typed at a type that Sw.Bytes.is_type passes are read, where their whole is, unchanged
# Labels at enums
# ---------------

def App.Q1() -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}

def and.is_closed(a: Bk.Term, +n: Nat, b: Bk.Term) -> Bool:
  Bool.and(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n))

def is_closed.shift(t: Bk.Term, +d: Nat, k: Nat, n: Nat) -> Bool:
  Th.Term.is_closed(Ev.Term.shift(t, d, k), Nat.add(n, d))

def is_closed.of2(t: Bk.Term, k: Nat, d: Nat) -> Bool:
  Th.Term.is_closed(t, Nat.add(k, 1n+d))

def is_closed.subst(t: Bk.Term, x: Bk.Term, +k: Nat, d: Nat) -> Bool:
  Th.Term.is_closed(Ev.Term.subst(t, Con{x, Nil{}}, k), Nat.add(k, d))

def subst.Var(t: Bk.Term, d: Nat) -> Bk.Term:
  Ev.Term.subst(t, Con{Bk.Term.Var{0n}, Nil{}}, d)

def has_lab.gen(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +A: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, cA: TD.ConvD<ds, A, Bk.Term.Enu{ks}>, x: RG.Typed<ds, Nil{}, Bk.Term.Lab{j}, A>) -> K.Yes(Th.Names.has(ks, j)):
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLab{+ks0, ek, eU}:
          {\{RF.FitEnu: +js0 => cA0 => w => {\{RC.SameEnu: e => RF.has_within(ks0, ks, j, (%e : K.Yes(Th.Names.within(ks0, _)); w), ek); \{}} : @s2: RC.SameEnu<ds, js0, ks> -> K.Yes(Th.Names.has(ks, j))}(RC.same_enu(ds, js0, ks, RC.conv(ds, Bk.Term.Enu{js0}, A, Bk.Term.Enu{ks}, TD.ConvD.sym(ds, A, Bk.Term.Enu{js0}, cA0), cA))); \{}} : @x2: RF.FitEnu<ds, A, ks0> -> K.Yes(Th.Names.has(ks, j))}(RF.fit_enu(ds, U, A, fit, U, {==}, ks0, RW.eq_conv(ds, U, Bk.Term.Enu{ks0}, eU)))

def has_lab(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +A: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, pa: TD.TypedD<ds, Nil{}, Bk.Term.Lab{j}, A>, cA: TD.ConvD<ds, A, Bk.Term.Enu{ks}>) -> K.Yes(Th.Names.has(ks, j)):
  has_lab.gen(ds, j, A, ks, cA, RG.gen(ds, Nil{}, Bk.Term.Lab{j}, A, pa, A, {==}))

def shift_closed(t: Bk.Term, +d: Nat, +k: Nat, +n: Nat, +ht: K.Yes(Th.Term.is_closed(t, n))) -> K.Yes(is_closed.shift(t, d, k, n)):
  match t:
    case Bk.Term.Var{+i}:
      Sz.bool(Nat.is_lt(i, k), b2 => K.Yes(Nat.is_lt(Ev.Term.shift.at(b2, i, d), Nat.add(n, d))), Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(n, d)), Sb.lt_add(i, n, d, Equal.sym(Bool, Nat.is_lt(i, n), True{}, ht))), (%MS.lt_cancel(i, n, d) : K.Yes(_); ht))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      K.and.i(is_closed.shift(x, d, k, n), is_closed.shift(T, d, k, n),
        shift_closed(x, d, k, n, K.and.l(Th.Term.is_closed(x, n), Th.Term.is_closed(T, n), ht)),
        shift_closed(T, d, k, n, K.and.r(Th.Term.is_closed(x, n), Th.Term.is_closed(T, n), ht)))
    case Bk.Term.Let{_, +v, +f}:
      K.and.i(is_closed.shift(v, d, k, n), Th.Term.is_closed(Ev.Term.shift(f, d, 1n+k), 1n+Nat.add(n, d)),
        shift_closed(v, d, k, n, K.and.l(Th.Term.is_closed(v, n), Th.Term.is_closed(f, 1n+n), ht)),
        shift_closed(f, d, 1n+k, 1n+n, K.and.r(Th.Term.is_closed(v, n), Th.Term.is_closed(f, 1n+n), ht)))
    case Bk.Term.Typ{+q}:
      shift_closed(q, d, k, n, ht)
    case Bk.Term.Min{+a, +b}:
      K.and.i(is_closed.shift(a, d, k, n), is_closed.shift(b, d, k, n),
        shift_closed(a, d, k, n, K.and.l(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)),
        shift_closed(b, d, k, n, K.and.r(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(is_closed.shift(A, d, k, n), Th.Term.is_closed(Ev.Term.shift(B, d, 1n+k), 1n+Nat.add(n, d)),
        shift_closed(A, d, k, n, K.and.l(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)),
        shift_closed(B, d, 1n+k, 1n+n, K.and.r(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)))
    case Bk.Term.Lam{_, +f}:
      shift_closed(f, d, 1n+k, 1n+n, ht)
    case Bk.Term.App{_, +f, +x}:
      K.and.i(is_closed.shift(f, d, k, n), is_closed.shift(x, d, k, n),
        shift_closed(f, d, k, n, K.and.l(Th.Term.is_closed(f, n), Th.Term.is_closed(x, n), ht)),
        shift_closed(x, d, k, n, K.and.r(Th.Term.is_closed(f, n), Th.Term.is_closed(x, n), ht)))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(is_closed.shift(A, d, k, n), Th.Term.is_closed(Ev.Term.shift(B, d, 1n+k), 1n+Nat.add(n, d)),
        shift_closed(A, d, k, n, K.and.l(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)),
        shift_closed(B, d, 1n+k, 1n+n, K.and.r(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)))
    case Bk.Term.Tup{_, +a, +b}:
      K.and.i(is_closed.shift(a, d, k, n), is_closed.shift(b, d, k, n),
        shift_closed(a, d, k, n, K.and.l(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)),
        shift_closed(b, d, k, n, K.and.r(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)))
    case Bk.Term.Prj{+h}:
      shift_closed(h, d, k, n, ht)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      K.and.i(is_closed.shift(h, d, k, n), is_closed.shift(m, d, k, n),
        shift_closed(h, d, k, n, K.and.l(Th.Term.is_closed(h, n), Th.Term.is_closed(m, n), ht)),
        shift_closed(m, d, k, n, K.and.r(Th.Term.is_closed(h, n), Th.Term.is_closed(m, n), ht)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +hbT = K.and.l(and.is_closed(a, n, b), Th.Term.is_closed(T, n), ht)
      K.and.i(Bool.and(is_closed.shift(a, d, k, n), is_closed.shift(b, d, k, n)), is_closed.shift(T, d, k, n),
        K.and.i(is_closed.shift(a, d, k, n), is_closed.shift(b, d, k, n),
          shift_closed(a, d, k, n, K.and.l(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), hbT)),
          shift_closed(b, d, k, n, K.and.r(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), hbT))),
        shift_closed(T, d, k, n, K.and.r(and.is_closed(a, n, b), Th.Term.is_closed(T, n), ht)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      -t3 = Th.Term.is_closed(Ev.Term.shift(P, d, 2n+k), 2n+Nat.add(n, d))
      +t2 = Th.Term.is_closed(e, n)
      +t1 = Th.Term.is_closed(P, 2n+n)
      +heP = K.and.l(Bool.and(t2, t1), Th.Term.is_closed(f, n), ht)
      K.and.i(Bool.and(is_closed.shift(e, d, k, n), t3), is_closed.shift(f, d, k, n),
        K.and.i(is_closed.shift(e, d, k, n), t3,
          shift_closed(e, d, k, n, K.and.l(t2, t1, heP)),
          shift_closed(P, d, 2n+k, 2n+n, K.and.r(t2, t1, heP))),
        shift_closed(f, d, k, n, K.and.r(Bool.and(t2, t1), Th.Term.is_closed(f, n), ht)))

def subst1_closed(t: Bk.Term, +x: Bk.Term, +k: Nat, +d: Nat, +ht: K.Yes(is_closed.of2(t, k, d)), +hx: K.Yes(Th.Term.is_closed(x, d))) -> K.Yes(is_closed.subst(t, x, k, d)):
  match t:
    case Bk.Term.Var{+i}:
      {\{MS.Tri.lt: +h2 => (%Sb.lift_lt(Con{x, Nil{}}, k, i, h2) : K.Yes(Th.Term.is_closed(_, Nat.add(k, d))); Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(k, d)), Sb.lt_add(i, k, d, h2))); \{MS.Tri.eq: e2 => (%e2 : K.Yes(Th.Term.is_closed(Ev.Term.lift(Con{x, Nil{}}, k, _), Nat.add(k, d))); %MS.lift_self(x, Nil{}, k) : K.Yes(Th.Term.is_closed(_, Nat.add(k, d))); %K.add.comm(d, k) : K.Yes(Th.Term.is_closed(Ev.Term.shift(x, k, 0n), _)); shift_closed(x, k, 0n, d, hx)); \{MS.Tri.gt: +j => +e2 => h2 => (%e2 : K.Yes(Th.Term.is_closed(Ev.Term.lift(Con{x, Nil{}}, k, _), Nat.add(k, d))); %Sb.lift_gt(x, k, j, h2) : K.Yes(Th.Term.is_closed(_, Nat.add(k, d))); (%K.add.succ(k, d) : K.Yes(Nat.is_lt(1n+j, _)); (%Equal.sym(Nat, 1n+j, i, e2) : K.Yes(Nat.is_lt(_, Nat.add(k, 1n+d))); ht))); \{}}}} : @w2: MS.Tri<i, k> -> K.Yes(Th.Term.is_closed(Ev.Term.lift(Con{x, Nil{}}, k, i), Nat.add(k, d)))}(MS.Tri.of(i, k))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +T}:
      K.and.i(is_closed.subst(a, x, k, d), is_closed.subst(T, x, k, d),
        subst1_closed(a, x, k, d, K.and.l(is_closed.of2(a, k, d), is_closed.of2(T, k, d), ht), hx),
        subst1_closed(T, x, k, d, K.and.r(is_closed.of2(a, k, d), is_closed.of2(T, k, d), ht), hx))
    case Bk.Term.Let{_, +v, +f}:
      K.and.i(is_closed.subst(v, x, k, d), Th.Term.is_closed(Ev.Term.subst(f, Con{x, Nil{}}, 1n+k), 1n+Nat.add(k, d)),
        subst1_closed(v, x, k, d, K.and.l(is_closed.of2(v, k, d), Th.Term.is_closed(f, 1n+Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(f, x, 1n+k, d, K.and.r(is_closed.of2(v, k, d), Th.Term.is_closed(f, 1n+Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Typ{+q}:
      subst1_closed(q, x, k, d, ht, hx)
    case Bk.Term.Min{+a, +b}:
      K.and.i(is_closed.subst(a, x, k, d), is_closed.subst(b, x, k, d),
        subst1_closed(a, x, k, d, K.and.l(is_closed.of2(a, k, d), is_closed.of2(b, k, d), ht), hx),
        subst1_closed(b, x, k, d, K.and.r(is_closed.of2(a, k, d), is_closed.of2(b, k, d), ht), hx))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(is_closed.subst(A, x, k, d), Th.Term.is_closed(Ev.Term.subst(B, Con{x, Nil{}}, 1n+k), 1n+Nat.add(k, d)),
        subst1_closed(A, x, k, d, K.and.l(is_closed.of2(A, k, d), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(B, x, 1n+k, d, K.and.r(is_closed.of2(A, k, d), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Lam{_, +f}:
      subst1_closed(f, x, 1n+k, d, ht, hx)
    case Bk.Term.App{_, +f, +a}:
      K.and.i(is_closed.subst(f, x, k, d), is_closed.subst(a, x, k, d),
        subst1_closed(f, x, k, d, K.and.l(is_closed.of2(f, k, d), is_closed.of2(a, k, d), ht), hx),
        subst1_closed(a, x, k, d, K.and.r(is_closed.of2(f, k, d), is_closed.of2(a, k, d), ht), hx))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(is_closed.subst(A, x, k, d), Th.Term.is_closed(Ev.Term.subst(B, Con{x, Nil{}}, 1n+k), 1n+Nat.add(k, d)),
        subst1_closed(A, x, k, d, K.and.l(is_closed.of2(A, k, d), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(B, x, 1n+k, d, K.and.r(is_closed.of2(A, k, d), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Tup{_, +a, +b}:
      K.and.i(is_closed.subst(a, x, k, d), is_closed.subst(b, x, k, d),
        subst1_closed(a, x, k, d, K.and.l(is_closed.of2(a, k, d), is_closed.of2(b, k, d), ht), hx),
        subst1_closed(b, x, k, d, K.and.r(is_closed.of2(a, k, d), is_closed.of2(b, k, d), ht), hx))
    case Bk.Term.Prj{+h}:
      subst1_closed(h, x, k, d, ht, hx)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      K.and.i(is_closed.subst(h, x, k, d), is_closed.subst(m, x, k, d),
        subst1_closed(h, x, k, d, K.and.l(is_closed.of2(h, k, d), is_closed.of2(m, k, d), ht), hx),
        subst1_closed(m, x, k, d, K.and.r(is_closed.of2(h, k, d), is_closed.of2(m, k, d), ht), hx))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +t2 = is_closed.of2(b, k, d)
      +t1 = is_closed.of2(a, k, d)
      +hbT = K.and.l(Bool.and(t1, t2), is_closed.of2(T, k, d), ht)
      K.and.i(Bool.and(is_closed.subst(a, x, k, d), is_closed.subst(b, x, k, d)), is_closed.subst(T, x, k, d),
        K.and.i(is_closed.subst(a, x, k, d), is_closed.subst(b, x, k, d),
          subst1_closed(a, x, k, d, K.and.l(t1, t2, hbT), hx),
          subst1_closed(b, x, k, d, K.and.r(t1, t2, hbT), hx)),
        subst1_closed(T, x, k, d, K.and.r(Bool.and(t1, t2), is_closed.of2(T, k, d), ht), hx))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +t5 = is_closed.of2(e, k, d)
      -t4 = Th.Term.is_closed(Ev.Term.subst(P, Con{x, Nil{}}, 2n+k), 2n+Nat.add(k, d))
      +t3 = Th.Term.is_closed(P, 2n+Nat.add(k, 1n+d))
      +heP = K.and.l(Bool.and(t5, t3), is_closed.of2(f, k, d), ht)
      K.and.i(Bool.and(is_closed.subst(e, x, k, d), t4), is_closed.subst(f, x, k, d),
        K.and.i(is_closed.subst(e, x, k, d), t4,
          subst1_closed(e, x, k, d, K.and.l(t5, t3, heP), hx),
          subst1_closed(P, x, 2n+k, d, K.and.r(t5, t3, heP), hx)),
        subst1_closed(f, x, k, d, K.and.r(Bool.and(t5, t3), is_closed.of2(f, k, d), ht), hx))

def qmin_closed.pick(a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, +a: Bk.Term, +b: Bk.Term, +d: Nat, ha: K.Yes(Th.Term.is_closed(a, d)), hb: K.Yes(Th.Term.is_closed(b, d))) -> K.Yes(Th.Term.is_closed(Th.Term.qmin.pick(a2, b2, a0, b0, both1, a, b), d)):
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
      K.and.i(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), ha, hb)

def closed_eq(-t: Bk.Term, -u: Bk.Term, -d: Nat, e: {t == u : Bk.Term}, h: K.Yes(Th.Term.is_closed(t, d))) -> K.Yes(Th.Term.is_closed(u, d)):
  %e : K.Yes(Th.Term.is_closed(_, d))
  h

def get_val(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      Bk.Term.Efq{}

def par_closed(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +d: Nat, +ht: K.Yes(Th.Term.is_closed(t, d))) -> K.Yes(Th.Term.is_closed(u, d)):
  match p:
    case Th.Par.var{+i, et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : K.Yes(Th.Term.is_closed(_, d))
      closed_eq(t, Bk.Term.Var{i}, d, et, ht)
    case Th.Par.ref{+k, _, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : K.Yes(Th.Term.is_closed(_, d))
      {==}
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Ann{x, T}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(x2, d), Th.Term.is_closed(T2, d), par_closed(ds, x, x2, px, d, K.and.l(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), h0)), par_closed(ds, T, T2, pT, d, K.and.r(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), h0)))
    case Th.Par.lett{+q, +v, +v2, +f, +f2, pv, pf, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Let{q, v, f}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(v2, d), Th.Term.is_closed(f2, 1n+d), par_closed(ds, v, v2, pv, d, K.and.l(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)), par_closed(ds, f, f2, pf, 1n+d, K.and.r(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)))
    case Th.Par.typ{+q, +q2, pq, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Typ{q}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      par_closed(ds, q, q2, pq, d, h0)
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Min{a, b}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)), par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)))
    case Th.Par.all{+q, +A, +A2, +B, +B2, pA, pB, et, eu}:
      +h0 = closed_eq(t, Bk.Term.All{q, A, B}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), par_closed(ds, A, A2, pA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)), par_closed(ds, B, B2, pB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)))
    case Th.Par.lam{q, p0, +f, +f2, pf, _, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Lam{q, f}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{p0, f2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      par_closed(ds, f, f2, pf, 1n+d, h0)
    case Th.Par.app{+q, +f, +f2, +x, +x2, pf, px, et, eu}:
      +h0 = closed_eq(t, Bk.Term.App{q, f, x}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(f2, d), Th.Term.is_closed(x2, d), par_closed(ds, f, f2, pf, d, K.and.l(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), h0)), par_closed(ds, x, x2, px, d, K.and.r(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), h0)))
    case Th.Par.sig{+q, +A, +A2, +B, +B2, pA, pB, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Sig{q, A, B}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), par_closed(ds, A, A2, pA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)), par_closed(ds, B, B2, pB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)))
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Tup{q, a, b}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)), par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)))
    case Th.Par.prj{+h, +h2, ph, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Prj{h}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      par_closed(ds, h, h2, ph, d, h0)
    case Th.Par.enu{ks, _, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : K.Yes(Th.Term.is_closed(_, d))
      {==}
    case Th.Par.lab{k, _, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : K.Yes(Th.Term.is_closed(_, d))
      {==}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Mat{k, h, m}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(h2, d), Th.Term.is_closed(m2, d), par_closed(ds, h, h2, ph, d, K.and.l(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), h0)), par_closed(ds, m, m2, pm, d, K.and.r(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), h0)))
    case Th.Par.efq{_, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : K.Yes(Th.Term.is_closed(_, d))
      {==}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Eql{a, b, T}, d, et, ht)
      +hab = K.and.l(and.is_closed(a, d, b), Th.Term.is_closed(T, d), h0)
      %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(and.is_closed(a2, d, b2), Th.Term.is_closed(T2, d),
        K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab)), par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab))),
        par_closed(ds, T, T2, pT, d, K.and.r(and.is_closed(a, d, b), Th.Term.is_closed(T, d), h0)))
    case Th.Par.rfl{_, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : K.Yes(Th.Term.is_closed(_, d))
      {==}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, et, eu}:
      +t2 = Th.Term.is_closed(e, d)
      +t1 = Th.Term.is_closed(P, 2n+d)
      +h0 = closed_eq(t, Bk.Term.Rwt{e, P, f}, d, et, ht)
      +heP = K.and.l(Bool.and(t2, t1), Th.Term.is_closed(f, d), h0)
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Bool.and(Th.Term.is_closed(e2, d), Th.Term.is_closed(P2, 2n+d)), Th.Term.is_closed(f2, d),
        K.and.i(Th.Term.is_closed(e2, d), Th.Term.is_closed(P2, 2n+d), par_closed(ds, e, e2, pe, d, K.and.l(t2, t1, heP)), par_closed(ds, P, P2, pP, 2n+d, K.and.r(t2, t1, heP))),
        par_closed(ds, f, f2, pf, d, K.and.r(Bool.and(t2, t1), Th.Term.is_closed(f, d), h0)))
    case Th.Par.delta{+k, +nm, +T, +o, +eg, +ec, _}:
      +ev = Equal.cong(Maybe<Bk.Def>, Bk.Term, x => get_val(x), Ev.Book.get(ds, k), Some{Bk.Def{nm, T, u, o}}, eg)
      %ev : K.Yes(Th.Term.is_closed(_, d))
      MS.closed_more(get_val(Ev.Book.get(ds, k)), d, (%Equal.sym(Bk.Term, get_val(Ev.Book.get(ds, k)), u, ev) : K.Yes(Th.Term.is_closed(_, 0n)); ec))
    case Th.Par.unann{+x, +T, px, et}:
      +h0 = closed_eq(t, Bk.Term.Ann{x, T}, d, et, ht)
      par_closed(ds, x, u, px, d, K.and.l(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), h0))
    case Th.Par.unlet{q, +v, +v2, +f, +f2, pv, pf, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Let{q, v, f}, d, et, ht)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : K.Yes(Th.Term.is_closed(_, d))
      subst1_closed(f2, v2, 0n, d, par_closed(ds, f, f2, pf, 1n+d, K.and.r(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)), par_closed(ds, v, v2, pv, d, K.and.l(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)))
    case Th.Par.beta{q, p0, +f, +f2, +x, +x2, pf, px, et, eu}:
      +h0 = closed_eq(t, Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, d, et, ht)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : K.Yes(Th.Term.is_closed(_, d))
      subst1_closed(f2, x2, 0n, d, par_closed(ds, f, f2, pf, 1n+d, K.and.l(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, d), h0)), par_closed(ds, x, x2, px, d, K.and.r(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, d), h0)))
    case Th.Par.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, et, eu}:
      +h0 = closed_eq(t, Te2.App.Prj(q, h, r, a, b), d, et, ht)
      +hab = K.and.r(Th.Term.is_closed(h, d), and.is_closed(a, d, b), h0)
      %Equal.sym(Bk.Term, u, Te2.App.App(q, r, h2, a2, b2), eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(and.is_closed(h2, d, a2), Th.Term.is_closed(b2, d),
        K.and.i(Th.Term.is_closed(h2, d), Th.Term.is_closed(a2, d), par_closed(ds, h, h2, ph, d, K.and.l(Th.Term.is_closed(h, d), and.is_closed(a, d, b), h0)), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab))),
        par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab)))
    case Th.Par.hit{q, +k, +h, +m, ph, et}:
      +h0 = closed_eq(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, d, et, ht)
      par_closed(ds, h, u, ph, d, K.and.l(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), K.and.l(and.is_closed(h, d, m), True{}, h0)))
    case Th.Par.miss{+q, +j, k, +h, +m, +m2, pm, _, et, eu}:
      +h0 = closed_eq(t, Te2.App.Mat(q, k, h, m, j), d, et, ht)
      %Equal.sym(Bk.Term, u, Te2.App.Lab(q, m2, j), eu) : K.Yes(Th.Term.is_closed(_, d))
      K.and.i(Th.Term.is_closed(m2, d), True{}, par_closed(ds, m, m2, pm, d, K.and.r(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), K.and.l(and.is_closed(h, d, m), True{}, h0))), {==})
    case Th.Par.cast{+P, +f, pf, et}:
      +h0 = closed_eq(t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, d, et, ht)
      par_closed(ds, f, u, pf, d, K.and.r(Bool.and(True{}, Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), h0))
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Min{a, b}, d, et, ht)
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : K.Yes(Th.Term.is_closed(_, d))
      qmin_closed.pick(Te2.is_quan.Q2(a2), Te2.is_quan.Q2(b2), Te2.is_quan.Q0(a2), Te2.is_quan.Q0(b2), Bool.and(Te2.is_quan.Q1(a2), Te2.is_quan.Q1(b2)), a2, b2, d,
        par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)),
        par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)))

def run_closed(+ds: List<&2, Bk.Def>, -t: Bk.Term, +u: Bk.Term, r: MF.Run<ds, t, u>, +d: Nat, +ht: K.Yes(Th.Term.is_closed(t, d))) -> K.Yes(Th.Term.is_closed(u, d)):
  match r:
    case MF.Run.refl{e}:
      %e : K.Yes(Th.Term.is_closed(_, d))
      ht
    case MF.Run.step{+m, s, rest}:
      run_closed(ds, m, u, rest, d, par_closed(ds, t, m, MP.Step.par(ds, t, m, s), d, ht))

def inst_var0_closed(t: Bk.Term, +d: Nat, +ht: K.Yes(Th.Term.is_closed(t, 1n+d))) -> {subst.Var(t, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      -t1 = Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, i)
      {\{MS.Tri.lt: h2 => Equal.sym(Bk.Term, Bk.Term.Var{i}, t1, Sb.lift_lt(Con{Bk.Term.Var{0n}, Nil{}}, d, i, h2)); \{MS.Tri.eq: e2 => (%e2 : {Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, _) == Bk.Term.Var{_} : Bk.Term}; Equal.sym(Bk.Term, Bk.Term.Var{d}, Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, d), MS.lift_self(Bk.Term.Var{0n}, Nil{}, d))); \{MS.Tri.gt: +j => e2 => h2 => K.ff({t1 == Bk.Term.Var{i} : Bk.Term}, Equal.trans(Bool, False{}, Nat.is_lt(j, d), True{}, h2, (%Equal.sym(Nat, 1n+j, i, e2) : K.Yes(Nat.is_lt(_, 1n+d)); ht))); \{}}}} : @w2: MS.Tri<i, d> -> {t1 == Bk.Term.Var{i} : Bk.Term}}(MS.Tri.of(i, d))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +T}:
      %inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(T, 1n+d), ht)) : {Bk.Term.Ann{subst.Var(a, d), subst.Var(T, d)} == Bk.Term.Ann{_, T} : Bk.Term}
      %inst_var0_closed(T, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(T, 1n+d), ht)) : {Bk.Term.Ann{subst.Var(a, d), subst.Var(T, d)} == Bk.Term.Ann{subst.Var(a, d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      -t2: Bk.Term = Bk.Term.Let{q, subst.Var(v, d), Ev.Term.subst(f, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d)}
      %inst_var0_closed(v, d, K.and.l(Th.Term.is_closed(v, 1n+d), Th.Term.is_closed(f, 2n+d), ht)) : {t2 == Bk.Term.Let{q, _, f} : Bk.Term}
      %inst_var0_closed(f, 1n+d, K.and.r(Th.Term.is_closed(v, 1n+d), Th.Term.is_closed(f, 2n+d), ht)) : {t2 == Bk.Term.Let{q, subst.Var(v, d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.Typ{x}, subst.Var(q, d), q, inst_var0_closed(q, d, ht))
    case Bk.Term.Min{+a, +b}:
      %inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)) : {Bk.Term.Min{subst.Var(a, d), subst.Var(b, d)} == Bk.Term.Min{_, b} : Bk.Term}
      %inst_var0_closed(b, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)) : {Bk.Term.Min{subst.Var(a, d), subst.Var(b, d)} == Bk.Term.Min{subst.Var(a, d), _} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      -t3: Bk.Term = Bk.Term.All{q, subst.Var(A, d), Ev.Term.subst(B, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d)}
      %inst_var0_closed(A, d, K.and.l(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)) : {t3 == Bk.Term.All{q, _, B} : Bk.Term}
      %inst_var0_closed(B, 1n+d, K.and.r(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)) : {t3 == Bk.Term.All{q, subst.Var(A, d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.Lam{q, x}, Ev.Term.subst(f, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d), f, inst_var0_closed(f, 1n+d, ht))
    case Bk.Term.App{+q, +f, +x}:
      %inst_var0_closed(f, d, K.and.l(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, 1n+d), ht)) : {Bk.Term.App{q, subst.Var(f, d), subst.Var(x, d)} == Bk.Term.App{q, _, x} : Bk.Term}
      %inst_var0_closed(x, d, K.and.r(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, 1n+d), ht)) : {Bk.Term.App{q, subst.Var(f, d), subst.Var(x, d)} == Bk.Term.App{q, subst.Var(f, d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      -t4: Bk.Term = Bk.Term.Sig{q, subst.Var(A, d), Ev.Term.subst(B, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d)}
      %inst_var0_closed(A, d, K.and.l(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)) : {t4 == Bk.Term.Sig{q, _, B} : Bk.Term}
      %inst_var0_closed(B, 1n+d, K.and.r(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)) : {t4 == Bk.Term.Sig{q, subst.Var(A, d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)) : {Bk.Term.Tup{q, subst.Var(a, d), subst.Var(b, d)} == Bk.Term.Tup{q, _, b} : Bk.Term}
      %inst_var0_closed(b, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)) : {Bk.Term.Tup{q, subst.Var(a, d), subst.Var(b, d)} == Bk.Term.Tup{q, subst.Var(a, d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.Prj{x}, subst.Var(h, d), h, inst_var0_closed(h, d, ht))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %inst_var0_closed(h, d, K.and.l(Th.Term.is_closed(h, 1n+d), Th.Term.is_closed(m, 1n+d), ht)) : {Bk.Term.Mat{k, subst.Var(h, d), subst.Var(m, d)} == Bk.Term.Mat{k, _, m} : Bk.Term}
      %inst_var0_closed(m, d, K.and.r(Th.Term.is_closed(h, 1n+d), Th.Term.is_closed(m, 1n+d), ht)) : {Bk.Term.Mat{k, subst.Var(h, d), subst.Var(m, d)} == Bk.Term.Mat{k, subst.Var(h, d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +t6 = Th.Term.is_closed(b, 1n+d)
      +t5 = Th.Term.is_closed(a, 1n+d)
      +hab = K.and.l(Bool.and(t5, t6), Th.Term.is_closed(T, 1n+d), ht)
      %inst_var0_closed(a, d, K.and.l(t5, t6, hab)) : {Bk.Term.Eql{subst.Var(a, d), subst.Var(b, d), subst.Var(T, d)} == Bk.Term.Eql{_, b, T} : Bk.Term}
      %inst_var0_closed(b, d, K.and.r(t5, t6, hab)) : {Bk.Term.Eql{subst.Var(a, d), subst.Var(b, d), subst.Var(T, d)} == Bk.Term.Eql{subst.Var(a, d), _, T} : Bk.Term}
      %inst_var0_closed(T, d, K.and.r(Bool.and(t5, t6), Th.Term.is_closed(T, 1n+d), ht)) : {Bk.Term.Eql{subst.Var(a, d), subst.Var(b, d), subst.Var(T, d)} == Bk.Term.Eql{subst.Var(a, d), subst.Var(b, d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +t8 = Th.Term.is_closed(P, 3n+d)
      +t7 = Th.Term.is_closed(e, 1n+d)
      +heP = K.and.l(Bool.and(t7, t8), Th.Term.is_closed(f, 1n+d), ht)
      %inst_var0_closed(e, d, K.and.l(t7, t8, heP)) : {Bk.Term.Rwt{subst.Var(e, d), Ev.Term.subst(P, Con{Bk.Term.Var{0n}, Nil{}}, 2n+d), subst.Var(f, d)} == Bk.Term.Rwt{_, P, f} : Bk.Term}
      %inst_var0_closed(P, 2n+d, K.and.r(t7, t8, heP)) : {Bk.Term.Rwt{subst.Var(e, d), Ev.Term.subst(P, Con{Bk.Term.Var{0n}, Nil{}}, 2n+d), subst.Var(f, d)} == Bk.Term.Rwt{subst.Var(e, d), _, f} : Bk.Term}
      %inst_var0_closed(f, d, K.and.r(Bool.and(t7, t8), Th.Term.is_closed(f, 1n+d), ht)) : {Bk.Term.Rwt{subst.Var(e, d), Ev.Term.subst(P, Con{Bk.Term.Var{0n}, Nil{}}, 2n+d), subst.Var(f, d)} == Bk.Term.Rwt{subst.Var(e, d), Ev.Term.subst(P, Con{Bk.Term.Var{0n}, Nil{}}, 2n+d), _} : Bk.Term}
      {==}

# Backward FitsD inversion on All, and Var inversion
# --------------------------------------------------

type FitAllBack<-ds: List<&2, Bk.Def>, -U: Bk.Term, -q: Bk.Quan, -C: Bk.Term, -D: Bk.Term> is Data:
  FitAllBack{A: Bk.Term, B: Bk.Term, c: TD.ConvD<ds, U, Bk.Term.All{q, A, B}>, pA: TD.FitsD<ds, C, A>, pB: TD.FitsD<ds, B, D>}

def fit_all_back.next(-ds: List<&2, Bk.Def>, -U: Bk.Term, -q: Bk.Quan, -C: Bk.Term, -D: Bk.Term, +A: Bk.Term, +B: Bk.Term, pA: TD.FitsD<ds, C, A>, pB: TD.FitsD<ds, B, D>, x: FitAllBack<ds, U, q, A, B>) -> FitAllBack<ds, U, q, C, D>:
  match x:
    case FitAllBack{A2, B2, c, qA, qB}:
      FitAllBack{A2, B2, c, TD.FitsD.trans{A, pA, qA}, TD.FitsD.trans{B, qB, pB}}

def fit_all_back.trans(-ds: List<&2, Bk.Def>, -U: Bk.Term, -M: Bk.Term, -q: Bk.Quan, -C: Bk.Term, -D: Bk.Term, x: FitAllBack<ds, M, q, C, D>, f: @+A: Bk.Term -> @+B: Bk.Term -> TD.ConvD<ds, M, Bk.Term.All{q, A, B}> -> FitAllBack<ds, U, q, A, B>) -> FitAllBack<ds, U, q, C, D>:
  match x:
    case FitAllBack{+A, +B, c, pA, pB}:
      fit_all_back.next(ds, U, q, C, D, A, B, pA, pB, f(A, B, c))

def fit_all_back(+ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term, p: TD.FitsD<ds, U, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}, +q: Bk.Quan, +C: Bk.Term, +D: Bk.Term, +c: TD.ConvD<ds, T1, Bk.Term.All{q, C, D}>) -> FitAllBack<ds, U, q, C, D>:
  match p:
    case TD.FitsD.conv{c1}:
      FitAllBack{C, D, RC.conv(ds, U, T1, Bk.Term.All{q, C, D}, (%t1 : TD.ConvD<ds, U, _>; c1), c), RC.fits_refl(ds, C), RC.fits_refl(ds, D)}
    case TD.FitsD.typ{_, +h, _, _, eT}:
      RF.apart(FitAllBack<ds, U, q, C, D>, ds, Bk.Term.Typ{h}, Bk.Term.All{q, C, D}, 0n, 1n, RF.at_form(ds, T, Bk.Term.Typ{h}, Bk.Term.All{q, C, D}, T1, t1, eT, c), {==}, {==}, {==})
    case TD.FitsD.enu{_, +js, _, _, eT}:
      RF.apart(FitAllBack<ds, U, q, C, D>, ds, Bk.Term.Enu{js}, Bk.Term.All{q, C, D}, 3n, 1n, RF.at_form(ds, T, Bk.Term.Enu{js}, Bk.Term.All{q, C, D}, T1, t1, eT, c), {==}, {==}, {==})
    case TD.FitsD.all{+q0, +A0, +B0, +C0, +D0, pA, pB, eU, eT}:
      {\{RC.SameAll: eq => cC => cD => FitAllBack{A0, B0, (%eq : TD.ConvD<ds, U, Bk.Term.All{_, A0, B0}>; RW.eq_conv(ds, U, Bk.Term.All{q0, A0, B0}, eU)), TD.FitsD.trans{C0, TD.FitsD.conv{TD.ConvD.sym(ds, C0, C, cC)}, pA}, TD.FitsD.trans{D0, pB, TD.FitsD.conv{cD}}}; \{}} : @s2: RC.SameAll<ds, q0, C0, D0, q, C, D> -> FitAllBack<ds, U, q, C, D>}(RC.same_all(ds, q0, C0, D0, q, C, D, RF.at_form(ds, T, Bk.Term.All{q0, C0, D0}, Bk.Term.All{q, C, D}, T1, t1, eT, c)))
    case TD.FitsD.trans{+M, p1, p2}:
      fit_all_back.trans(ds, U, M, q, C, D, fit_all_back(ds, M, T, p2, T1, t1, q, C, D, c), A => B => c0 => fit_all_back(ds, U, M, p1, M, {==}, q, A, B, c0))

def two_typed_ctx(+ds: List<&2, Bk.Def>, +S: Bk.Term, +F: Bk.Term, +G: Bk.Term, x: SM.Pair2<ds, S, F.Name.do(), F, G>) ->
  TD.TypedD<ds, Con{G, Con{F, Nil{}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{F.Name.do()}, Te.Tup.Q1()}, S>:
  match x:
    case SM.Pair2{+A, +B, +C0, +E, eS, a, cB, cC, +kF, +kG, e}:
      +t3: Bk.Term = Bk.Term.Var{0n}
      +t1: Bk.Term = Bk.Term.Var{1n}
      +t4 = Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, t1)
      +t2 = Ev.Term.subst(E, Con{t1, Nil{}}, 1n)
      +Gm = {Con{G, Con{F, Nil{}}} : List<&2, Bk.Term>}
      +pf = {(%Equal.sym(Bk.Term, F, Ev.Term.shift(F, 2n, 0n), MS.closed_up(F, 2n, 0n, kF)) : TD.TypedD<ds, Gm, t1, _>; TD.TypedD.var{1n, F, {==}, {==}, {==}}) : TD.TypedD<ds, Gm, t1, F>}
      +pg = {(%Equal.sym(Bk.Term, G, Ev.Term.shift(G, 1n, 0n), MS.closed_up(G, 1n, 0n, kG)) : TD.TypedD<ds, Gm, t3, _>; TD.TypedD.var{0n, G, {==}, {==}, {==}}) : TD.TypedD<ds, Gm, t3, G>}
      TD.TypedD.tup{Bk.Quan.Q1{}, Bk.Term.Lab{F.Name.do()}, Te.Tup.Q1(), A, B,
        TO.typed_closed(ds, Gm, Bk.Term.Lab{F.Name.do()}, A, SM.lab_typed(ds, A, F.Name.do(), a)),
        TD.TypedD.conv{Bk.Term.Sig{Bk.Quan.Q1{}, F, C0},
          TD.TypedD.tup{Bk.Quan.Q1{}, t1, Bk.Term.Tup{Bk.Quan.Q1{}, t3, Te.Lab.unit()}, F, C0, pf,
            TD.TypedD.conv{t4,
              TD.TypedD.tup{Bk.Quan.Q1{}, t3, Te.Lab.unit(), Ev.Term.inst(G, t1), t2,
                (%MS.closed_any(G, Con{t1, Nil{}}, 0n, kG) : TD.TypedD<ds, Gm, t3, _>; pg),
                {\{SM.Enum: +ks => c => h => TD.TypedD.conv{Bk.Term.Enu{ks}, TD.TypedD.lab{Pg.Program.name.unit(), ks, h, {==}, {==}}, TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(t2, t3), Bk.Term.Enu{ks}, TD.ConvD.subst(ds, t2, Bk.Term.Enu{ks}, TD.ConvD.subst(ds, E, Bk.Term.Enu{ks}, c, Con{t1, Nil{}}, 1n), Con{t3, Nil{}}, 0n))}}; \{}} : @x2: SM.Enum<ds, E, Pg.Program.name.unit()> -> TD.TypedD<ds, Gm, Te.Lab.unit(), Ev.Term.inst(t2, t3)>}(e), {==}, {==}},
              TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(C0, t1), t4, TD.ConvD.subst(ds, C0, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{t1, Nil{}}, 0n))}},
            {==}, {==}},
          TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(B, Bk.Term.Lab{F.Name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C0}, cB)}},
        {==}, eS}

def eta_fits.back(+es: List<&2, Bk.Def>, +G: Bk.Term, +C: Bk.Term, +A0: Bk.Term, +B0: Bk.Term, +A1: Bk.Term, +B1: Bk.Term,
  +kG: K.Yes(Th.Term.is_closed(G, 0n)), fA0: TD.FitsD<es, F.Type.bytes(), A0>, fB0: TD.FitsD<es, B0, C>, fA1: TD.FitsD<es, Ev.Term.shift(A0, 1n, 0n), A1>, fB1: TD.FitsD<es, Ev.Term.inst(B1, Bk.Term.Var{0n}), B0>,
  x: FitAllBack<es, G, Bk.Quan.Q1{}, A1, B1>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case FitAllBack{+A2, +B2, TD.ConvD{+m, +pa, pb}, fA2, fB2}:
      -t1 = Ev.Term.subst(Th.Term.up(A0), Con{Bk.Term.Rfl{}, Nil{}}, 0n)
      {\{RC.RunAll: +mA => +mB => rA => rB => +em => (+t2: Bk.Term = Bk.Term.All{Bk.Quan.Q1{}, mA, mB}; (+km = closed_eq(m, t2, 0n, em, run_closed(es, G, m, pa, 0n, kG)); +kmA = K.and.l(Th.Term.is_closed(mA, 0n), Th.Term.is_closed(mB, 1n), km); +kmB = K.and.r(Th.Term.is_closed(mA, 0n), Th.Term.is_closed(mB, 1n), km); +fA_up = {TD.FitsD.trans{A1, fA1, TD.FitsD.trans{A2, fA2, TD.FitsD.conv{TD.ConvD{mA, rA, MF.Run.refl{{==}}}}}} : TD.FitsD<es, Ev.Term.shift(A0, 1n, 0n), mA>}; +fA_sub = TD.FitsD.subst(es, Th.Term.up(A0), mA, fA_up, Con{Bk.Term.Rfl{}, Nil{}}, 0n); +eA0 = Equal.trans(Bk.Term, t1, Ev.Term.subst(A0, Nil{}, 0n), A0, TB.subst_up(A0, Bk.Term.Rfl{}, Nil{}), Equal.sym(Bk.Term, A0, Ev.Term.subst(A0, Nil{}, 0n), Sb.subst_nil(A0, 0n))); +ffA = {TD.FitsD.trans{A0, fA0, (%eA0 : TD.FitsD<es, _, mA>; (%Equal.sym(Bk.Term, mA, Ev.Term.subst(mA, Con{Bk.Term.Rfl{}, Nil{}}, 0n), MS.closed_any(mA, Con{Bk.Term.Rfl{}, Nil{}}, 0n, kmA)) : TD.FitsD<es, t1, _>; fA_sub))} : TD.FitsD<es, F.Type.bytes(), mA>}; +fB_up = {TD.FitsD.trans{B2, TD.FitsD.conv{TD.ConvD{mB, MF.Run.refl{{==}}, rB}}, fB2} : TD.FitsD<es, mB, B1>}; +fB_sub = TD.FitsD.subst(es, mB, B1, fB_up, Con{Bk.Term.Var{0n}, Nil{}}, 0n); +ffB = {TD.FitsD.trans{Ev.Term.inst(B1, Bk.Term.Var{0n}), (%inst_var0_closed(mB, 0n, kmB) : TD.FitsD<es, _, Ev.Term.inst(B1, Bk.Term.Var{0n})>; fB_sub), TD.FitsD.trans{B0, fB1, fB0}} : TD.FitsD<es, mB, C>}; TD.FitsD.trans{t2, TD.FitsD.conv{TD.ConvD{t2, (%em : MF.Run<es, G, _>; pa), MF.Run.refl{{==}}}}, TD.FitsD.all{Bk.Quan.Q1{}, mA, mB, F.Type.bytes(), C, ffA, ffB, {==}, {==}}})); \{}} : @ra2: RC.RunAll<es, Bk.Quan.Q1{}, A2, B2, m> -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>}(RC.run_all(es, Bk.Term.All{Bk.Quan.Q1{}, A2, B2}, m, pb, Bk.Quan.Q1{}, A2, B2, {==}))

def eta_fits.app(+es: List<&2, Bk.Def>, +F: Bk.Term, +G: Bk.Term, +C: Bk.Term, +A0: Bk.Term, +B0: Bk.Term,
  +kG: K.Yes(Th.Term.is_closed(G, 0n)), fA0: TD.FitsD<es, F.Type.bytes(), A0>, fB0: TD.FitsD<es, B0, C>,
  x: RG.Typed<es, Con{A0, Con{G, Con{F, Nil{}}}}, App.Q1(), B0>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenApp{+A1, +B1, p1, p0, eU}:
          +t1: Bk.Term = Bk.Term.All{Bk.Quan.Q1{}, A1, B1}
          +Gm = {Con{A0, Con{G, Con{F, Nil{}}}} : List<&2, Bk.Term>}
          +fG = {(%Equal.sym(Bk.Term, G, Ev.Term.shift(G, 2n, 0n), MS.closed_up(G, 2n, 0n, kG)) : TD.FitsD<es, _, t1>; Swhole_.var_fits(es, Gm, Bk.Term.Var{1n}, t1, p1, 1n, G, {==}, {==})) : TD.FitsD<es, G, t1>}
          +fA1 = Swhole_.var_fits(es, Gm, Bk.Term.Var{0n}, A1, p0, 0n, A0, {==}, {==})
          +fB1 = {(%eU : TD.FitsD<es, _, B0>; fit) : TD.FitsD<es, Ev.Term.inst(B1, Bk.Term.Var{0n}), B0>}
          eta_fits.back(es, G, C, A0, B0, A1, B1, kG, fA0, fB0, fA1, fB1, fit_all_back(es, G, t1, fG, t1, {==}, Bk.Quan.Q1{}, A1, B1, TD.ConvD.refl(es, t1)))

def eta_fits(+es: List<&2, Bk.Def>, +F: Bk.Term, +G: Bk.Term, +C: Bk.Term, +kG: K.Yes(Th.Term.is_closed(G, 0n)),
  x: RG.Typed<es, Con{G, Con{F, Nil{}}}, Bk.Term.Lam{Bk.Quan.Q1{}, App.Q1()}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLam{+p0, +A0, +B0, _, _, pf, eU}:
          {\{RF.AllFits: _ => fA0 => fB0 => eta_fits.app(es, F, G, C, A0, B0, kG, fA0, fB0, RG.gen(es, Con{A0, Con{G, Con{F, Nil{}}}}, App.Q1(), B0, pf, B0, {==})); \{}} : @af2: RF.AllFits<es, p0, A0, B0, Bk.Quan.Q1{}, F.Type.bytes(), C> -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>}(RF.fits_all(es, p0, A0, B0, Bk.Quan.Q1{}, F.Type.bytes(), C, (%eU : TD.FitsD<es, _, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>; fit)))

# what a request typed at C says
type AskQ1<-es: List<&2, Bk.Def>, -C: Bk.Term, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, -ru: Bk.Term, -cu: Bk.Term> is Type:
  AskQ1{
    e1: {q1 == Bk.Quan.Q1{} : Bk.Quan},
    e2: {q2 == Bk.Quan.Q1{} : Bk.Quan},
    e3: {q3 == Bk.Quan.Q1{} : Bk.Quan},
    hr: @+o: List<&2, Word(8n)> -> {Pg.Program.unbytes(B.Term.whole(By.nf(ru))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} -> {Pg.Program.unbytes(By.nf(ru)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
    tc: TD.TypedD<es, Nil{}, cu, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>
  }

def ask.pair2(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +A: Bk.Term, +B: Bk.Term, +F: Bk.Term, +G: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: K.Yes(Th.Term.is_closed(C, 0n)), +cC: TD.ConvD<es, C, Te3.Sig.Q1(A, B)>, +hF: K.Yes(Sw.Bytes.is_type(bk, Sw.Type.form(bk, F))),
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>, +hj: K.Yes(Sd.Name.is_eq(j, F.Name.do())),
  e1: {q1 == Bk.Quan.Q1{} : Bk.Quan}, pr1: TD.TypedD<es, Nil{}, Te3.Tup.Tup(q2, ru, q3, cu, un), Ev.Term.inst(B, Bk.Term.Lab{j})>,
  +p2: SM.Pair2<es, Te3.Sig.Q1(A, B), F.Name.do(), F, G>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match p2:
    case SM.Pair2{+A0, +B0, +C0, +E0, eS, _, cB0, cC0, _, +kG, _}:
      +t14 = Te3.Sig.Q1(A, B)
      +t9: Bk.Term = Bk.Term.Lam{Bk.Quan.Q1{}, App.Q1()}
      +t6: Bk.Term = Bk.Term.Var{1n}
      +t5: Bk.Term = Bk.Term.Var{0n}
      +t4: Bk.Term = Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}
      +t1: Bk.Term = Bk.Term.Lab{F.Name.do()}
      +eB = Equal.cong(Bk.Term, Bk.Term, s => RC.Sig.B(s), t14, Bk.Term.Sig{Bk.Quan.Q1{}, A0, B0}, eS)
      +cB = {(%Equal.sym(Bk.Term, B, B0, eB) : TD.ConvD<es, Ev.Term.inst(_, t1), Bk.Term.Sig{Bk.Quan.Q1{}, F, C0}>; cB0) : TD.ConvD<es, Ev.Term.inst(B, t1), Bk.Term.Sig{Bk.Quan.Q1{}, F, C0}>}
      +pr1d = {(%Np.name.eq(j, F.Name.do(), hj) : TD.TypedD<es, Nil{}, Te3.Tup.Tup(q2, ru, q3, cu, un), Ev.Term.inst(B, Bk.Term.Lab{_})>; pr1) : TD.TypedD<es, Nil{}, Te3.Tup.Tup(q2, ru, q3, cu, un), Ev.Term.inst(B, t1)>}
      {\{Wh.At1: e2 => pru => pr2 => {\{Wh.At1: e3 => pcu0 => _ => (+pcu = {(%Equal.sym(Bk.Term, G, Ev.Term.inst(G, ru), MS.closed_any(G, Con{ru, Nil{}}, 0n, kG)) : TD.TypedD<es, Nil{}, cu, _>; pcu0) : TD.TypedD<es, Nil{}, cu, G>}; +plam = {(+Gm = {Con{G, Con{F, Nil{}}} : List<&2, Bk.Term>}; +T = {t4 : Bk.Term}; +t12: Bk.Term = Bk.Term.All{Bk.Quan.Q1{}, C, T}; +u = {Bk.Term.Tup{Bk.Quan.Q1{}, t1, Te.Tup.Q1()} : Bk.Term}; +r1 = {Te.Tup.Q1() : Bk.Term}; +r2 = {Bk.Term.Tup{Bk.Quan.Q1{}, t5, Te.Lab.unit()} : Bk.Term}; +lm = {t9 : Bk.Term}; +mt = {Bk.Term.Mat{Pg.Program.name.unit(), lm, Bk.Term.Efq{}} : Bk.Term}; +t2: Bk.Term = Bk.Term.Lam{Bk.Quan.Q1{}, mt}; +t8: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t2, t5}, Te.Lab.unit()}; +h2 = {Bk.Term.Prj{t2} : Bk.Term}; +t3: Bk.Term = Bk.Term.Lam{Bk.Quan.Q1{}, h2}; +t11: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t3, t6}, r2}; +h1 = {Bk.Term.Prj{t3} : Bk.Term}; +ms = {F.Term.lam(F.Term.lam(F.Term.lam(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{2n}, t6}))) : Bk.Term}; +hd = {Bk.Term.Mat{F.Name.do(), h1, ms} : Bk.Term}; +t13: Bk.Term = Bk.Term.Prj{hd}; +t10: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, hd, t1}, r1}; +t7: Bk.Term = Bk.Term.App{Bk.Quan.Q1{}, t13, u}; +pt = TO.typed_closed(es, Gm, t13, t12, {\{RT.Both: _ => pv => pv; \{}} : @b2: RT.Both<es, t12, t13> -> TD.TypedD<es, Nil{}, t13, t12>}(RT.looked(es, es, book, F.Name.own(F.Name.do()), F.Def.turn(C), ht))); +pu = {TD.TypedD.conv{t14, two_typed_ctx(es, t14, F, G, p2), TD.FitsD.conv{TD.ConvD.sym(es, C, t14, cC)}} : TD.TypedD<es, Gm, u, C>}; +p0 = {(%Equal.sym(Bk.Term, T, Ev.Term.inst(T, u), MS.closed_any(T, Con{u, Nil{}}, 0n, K.and.i(True{}, Th.Term.is_closed(C, 1n), {==}, MS.closed_more(C, 1n, hc)))) : TD.TypedD<es, Gm, t7, _>; TD.TypedD.app{Bk.Quan.Q1{}, t13, u, C, T, pt, pu, {==}, {==}}) : TD.TypedD<es, Gm, t7, T>}; +p1 = RT.keeps_type()(es, book, Gm, t7, t10, T, p0, Th.Par.split{Bk.Quan.Q1{}, Bk.Quan.Q1{}, hd, hd, t1, t1, r1, r1, P.refl(es, hd), P.refl(es, t1), P.refl(es, r1), {==}, {==}}); +p2a = RT.keeps_type()(es, book, Gm, t10, Bk.Term.App{Bk.Quan.Q1{}, h1, r1}, T, p1, Th.Par.app{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, hd, t1}, h1, r1, r1, Th.Par.hit{Bk.Quan.Q1{}, F.Name.do(), h1, ms, P.refl(es, h1), {==}}, P.refl(es, r1), {==}, {==}}); +p3 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, h1, r1}, t11, T, p2a, Th.Par.split{Bk.Quan.Q1{}, Bk.Quan.Q1{}, t3, t3, t6, t6, r2, r2, P.refl(es, t3), P.refl(es, t6), P.refl(es, r2), {==}, {==}}); +p4 = RT.keeps_type()(es, book, Gm, t11, Bk.Term.App{Bk.Quan.Q1{}, h2, r2}, T, p3, Th.Par.app{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t3, t6}, h2, r2, r2, Th.Par.beta{Bk.Quan.Q1{}, Bk.Quan.Q1{}, h2, h2, t6, t6, P.refl(es, h2), P.refl(es, t6), {==}, {==}}, P.refl(es, r2), {==}, {==}}); +p5 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, h2, r2}, t8, T, p4, Th.Par.split{Bk.Quan.Q1{}, Bk.Quan.Q1{}, t2, t2, t5, t5, Te.Lab.unit(), Te.Lab.unit(), P.refl(es, t2), P.refl(es, t5), P.refl(es, Te.Lab.unit()), {==}, {==}}); +p6 = RT.keeps_type()(es, book, Gm, t8, Bk.Term.App{Bk.Quan.Q1{}, mt, Te.Lab.unit()}, T, p5, Th.Par.app{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, t2, t5}, mt, Te.Lab.unit(), Te.Lab.unit(), Th.Par.beta{Bk.Quan.Q1{}, Bk.Quan.Q1{}, mt, mt, t5, t5, P.refl(es, mt), P.refl(es, t5), {==}, {==}}, P.refl(es, Te.Lab.unit()), {==}, {==}}); RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, mt, Te.Lab.unit()}, lm, T, p6, Th.Par.hit{Bk.Quan.Q1{}, Pg.Program.name.unit(), lm, Bk.Term.Efq{}, P.refl(es, lm), {==}})) : TD.TypedD<es, Con{G, Con{F, Nil{}}}, t9, t4>}; +fit = eta_fits(es, F, G, C, kG, RG.gen(es, Con{G, Con{F, Nil{}}}, t9, t4, plam, t4, {==})); AskQ1{e1, e2, e3, +o => +h => (%Wh.bytes_fix(o, es, live, bk, sub, ru, Sw.Type.form(bk, F), RW.at_conv(es, ru, F, Sw.Type.form(bk, F), pru, SM.form(es, live, bk, sub, F)), hF, h) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; h), TD.TypedD.conv{G, pcu, fit}}); \{}} : @x32: Wh.At1<es, q3, cu, Bk.Term.Lab{un}, Ev.Term.inst(G, ru), Ev.Term.subst(E0, Con{ru, Nil{}}, 1n)> -> AskQ1<es, C, q1, q2, q3, ru, cu>}(Wh.at1(es, q3, cu, Bk.Term.Lab{un}, Ev.Term.inst(C0, ru), Ev.Term.inst(G, ru), Ev.Term.subst(E0, Con{ru, Nil{}}, 1n), pr2, TD.ConvD.subst(es, C0, Bk.Term.Sig{Bk.Quan.Q1{}, G, E0}, cC0, Con{ru, Nil{}}, 0n))); \{}} : @x22: Wh.At1<es, q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}, F, C0> -> AskQ1<es, C, q1, q2, q3, ru, cu>}(Wh.at1(es, q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}, Ev.Term.inst(B, t1), F, C0, pr1d, cB))

def ask.two(xm: Maybe<&2, Sw.Two>, +es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +A: Bk.Term, +B: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: K.Yes(Th.Term.is_closed(C, 0n)), +cC: TD.ConvD<es, C, Te3.Sig.Q1(A, B)>,
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, Te3.Sig.Q1(A, B), F.Name.do())) == xm : Maybe<&2, Sw.Two>}, htwo: K.Yes(F.Ask.two(bk, xm)),
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>, +hj: K.Yes(Sd.Name.is_eq(j, F.Name.do())),
  e1: {q1 == Bk.Quan.Q1{} : Bk.Quan}, pr1: TD.TypedD<es, Nil{}, Te3.Tup.Tup(q2, ru, q3, cu, un), Ev.Term.inst(B, Bk.Term.Lab{j})>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match xm:
    case None{}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, htwo)
    case Some{Sw.Two{+F, +G}}:
      ask.pair2(es, book, live, bk, sub, C, A, B, F, G, ht, hc, cC, htwo, q1, q2, q3, j, ru, cu, un, hj, e1, pr1,
        SM.pair2(es, live, bk, sub, Te3.Sig.Q1(A, B), F.Name.do(), F, G, ex))

def ask.sig(S: Bk.Term, +es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: K.Yes(Th.Term.is_closed(C, 0n)), +cC: TD.ConvD<es, C, S>,
  +hk: K.Yes(F.Ask.is_type(bk, S)),
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Te3.Tup.Tup(q2, ru, q3, cu, un)}, C>, +hj: K.Yes(Sd.Name.is_eq(j, F.Name.do()))) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match S:
    case Bk.Term.Sig{+q, +A, +B}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
        case Bk.Quan.Q1{}:
          +t1 = Sw.Type.two(bk, Sw.Type.arm(bk, Te3.Sig.Q1(A, B), F.Name.do()))
          {\{Bk.Term.Enu: +ks => cA2 => he2 => {\{Wh.At1: e1 => pj => pr1 => (+has = {(%Np.name.eq(j, F.Name.do(), hj) : K.Yes(Th.Names.has(ks, _)); has_lab(es, j, A, ks, pj, cA2)) : K.Yes(Th.Names.has(ks, F.Name.do()))}; ask.two(t1, es, book, live, bk, sub, C, A, B, ht, hc, cC, {==}, (%has : K.Yes(Bool.or(Bool.not(_), F.Ask.two(bk, t1))); he2), q1, q2, q3, j, ru, cu, un, hj, e1, pr1)); \{}} : @x12: Wh.At1<es, q1, Bk.Term.Lab{j}, Te3.Tup.Tup(q2, ru, q3, cu, un), A, B> -> AskQ1<es, C, q1, q2, q3, ru, cu>}(Wh.at1(es, q1, Bk.Term.Lab{j}, Te3.Tup.Tup(q2, ru, q3, cu, un), C, A, B, pu, cC)); \{Bk.Term.Var: _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Ref: _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Ann: _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Let: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Typ: _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Min: _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.All: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Lam: _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.App: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Sig: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Tup: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Prj: _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Lab: _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Mat: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Efq: cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Eql: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Rfl: cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{Bk.Term.Rwt: _ => _ => _ => cA2 => he2 => K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he2); \{}}}}}}}}}}}}}}}}}}}} : @E2: Bk.Term -> @cA2: TD.ConvD<es, A, E2> -> @+he2: K.Yes(F.Ask.enu(bk, E2, Te3.Sig.Q1(A, B))) -> AskQ1<es, C, q1, q2, q3, ru, cu>}(Sw.Type.form(bk, A), SM.form(es, live, bk, sub, A), hk)
        case Bk.Quan.Q2{}:
          K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Var{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Ref{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Ann{_, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Let{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Typ{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Min{_, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.All{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Lam{_, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.App{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Tup{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Prj{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Enu{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Lab{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Mat{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Efq{}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Eql{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Rfl{}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)

# 5e: a term Do{ru, cu} at the closed state type C, where %do is F.Def.turn(C) and F.Ask.is_type holds of C's form
def ask.q1(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: K.Yes(Cl.Book.is_live(es)), +C: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: K.Yes(Th.Term.is_closed(C, 0n)),
  +hk: K.Yes(F.Ask.is_type(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), Sw.Type.form(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), C))),
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  +pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Te3.Tup.Tup(q2, ru, q3, cu, un)}, C>, +hj: K.Yes(Sd.Name.is_eq(j, F.Name.do()))) ->
  AskQ1<es, C, q1, q2, q3, ru, cu>:
  +bk = Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{})
  +sub = SM.sub_reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}, Unit{})
  ask.sig(Sw.Type.form(bk, C), es, book, live, bk, sub, C, ht, hc, SM.form(es, live, bk, sub, C), hk, q1, q2, q3, j, ru, cu, un, pu, hj)
