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
import ../../../Theory/proofs/free.bend as Fr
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
import ../../../Theory/proofs/swap_test.bend as ST
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/bytes.bend as By
import ../../Prims/proofs/kit.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../Facts/impl.bend as F
import ./whole_bytes.bend as B

# Wholes of nf
# ------------

# the whole of nf t is nf t
def Fix(t: Bk.Term) -> Type:
  {B.Term.whole(By.nf(t)) == By.nf(t) : Bk.Term}

def is_lab(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def is_tup(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

type TupOf<-x: Bk.Term, -q: Bk.Quan, -y: Bk.Term, -z: Bk.Term> is Data:
  TupOf{q0: Bk.Quan, a: Bk.Term, b: Bk.Term, ex: {x == Bk.Term.Tup{q0, a, b} : Bk.Term}, eq: {Cd.Quan.whole(q0) == q : Bk.Quan}, ea: {B.Term.whole(By.nf(a)) == y : Bk.Term}, eb: {B.Term.whole(By.nf(b)) == z : Bk.Term}}

# x, whose whole of nf is the label k, is that label
def lab_of(x: Bk.Term, -k: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(x)) == Bk.Term.Lab{k} : Bk.Term}) -> {x == Bk.Term.Lab{k} : Bk.Term}:
  match x:
    case Bk.Term.Var{+z0}:
      K.ff({Bk.Term.Var{z0} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Var{z0})), Bk.Term.Lab{k}, e))
    case Bk.Term.Ref{+z0}:
      K.ff({Bk.Term.Ref{z0} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Ref{z0})), Bk.Term.Lab{k}, e))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Bk.Term.Ann{z0, z1} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Ann{z0, z1})), Bk.Term.Lab{k}, e))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Bk.Term.Let{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Let{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Typ{+z0}:
      K.ff({Bk.Term.Typ{z0} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Typ{z0})), Bk.Term.Lab{k}, e))
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Bk.Term.Min{z0, z1} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Min{z0, z1})), Bk.Term.Lab{k}, e))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Bk.Term.All{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.All{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Bk.Term.Lam{z0, z1} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Lam{z0, z1})), Bk.Term.Lab{k}, e))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Bk.Term.App{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.App{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Bk.Term.Sig{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Sig{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({Bk.Term.Tup{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Tup{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Prj{+z0}:
      K.ff({Bk.Term.Prj{z0} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Prj{z0})), Bk.Term.Lab{k}, e))
    case Bk.Term.Enu{+z0}:
      K.ff({Bk.Term.Enu{z0} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Enu{z0})), Bk.Term.Lab{k}, e))
    case Bk.Term.Lab{+z0}:
      e
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Bk.Term.Mat{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Mat{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Efq{}:
      K.ff({Bk.Term.Efq{} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Efq{})), Bk.Term.Lab{k}, e))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Bk.Term.Eql{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Eql{z0, z1, z2})), Bk.Term.Lab{k}, e))
    case Bk.Term.Rfl{}:
      K.ff({Bk.Term.Rfl{} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Rfl{})), Bk.Term.Lab{k}, e))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Bk.Term.Rwt{z0, z1, z2} == Bk.Term.Lab{k} : Bk.Term}, Equal.cong(Bk.Term, Bool, s => is_lab(s), B.Term.whole(By.nf(Bk.Term.Rwt{z0, z1, z2})), Bk.Term.Lab{k}, e))

# x, whose whole of nf is a pair, is a pair, of parts whose wholes of nf are those of the pair
def tup_of(x: Bk.Term, -q: Bk.Quan, -y: Bk.Term, -z: Bk.Term, +e: {B.Term.whole(By.nf(x)) == Bk.Term.Tup{q, y, z} : Bk.Term}) -> TupOf<x, q, y, z>:
  match x:
    case Bk.Term.Var{+z0}:
      K.ff(TupOf<Bk.Term.Var{z0}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Var{z0})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Ref{+z0}:
      K.ff(TupOf<Bk.Term.Ref{z0}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Ref{z0})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(TupOf<Bk.Term.Ann{z0, z1}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Ann{z0, z1})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.Let{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Let{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Typ{+z0}:
      K.ff(TupOf<Bk.Term.Typ{z0}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Typ{z0})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Min{+z0, +z1}:
      K.ff(TupOf<Bk.Term.Min{z0, z1}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Min{z0, z1})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.All{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.All{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(TupOf<Bk.Term.Lam{z0, z1}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Lam{z0, z1})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.App{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.App{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.Sig{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Sig{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      TupOf{z0, z1, z2, {==}, Equal.cong(Bk.Term, Bk.Quan, s => RW.Tup.q(s), B.Term.whole(By.nf(Bk.Term.Tup{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e), Equal.cong(Bk.Term, Bk.Term, s => RW.Tup.a(s), B.Term.whole(By.nf(Bk.Term.Tup{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e), Equal.cong(Bk.Term, Bk.Term, s => RW.Tup.b(s), B.Term.whole(By.nf(Bk.Term.Tup{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e)}
    case Bk.Term.Prj{+z0}:
      K.ff(TupOf<Bk.Term.Prj{z0}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Prj{z0})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Enu{+z0}:
      K.ff(TupOf<Bk.Term.Enu{z0}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Enu{z0})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Lab{+z0}:
      K.ff(TupOf<Bk.Term.Lab{z0}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Lab{z0})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.Mat{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Mat{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Efq{}:
      K.ff(TupOf<Bk.Term.Efq{}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Efq{})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.Eql{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Eql{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Rfl{}:
      K.ff(TupOf<Bk.Term.Rfl{}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Rfl{})), Bk.Term.Tup{q, y, z}, e))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(TupOf<Bk.Term.Rwt{z0, z1, z2}, q, y, z>, Equal.cong(Bk.Term, Bool, s => is_tup(s), B.Term.whole(By.nf(Bk.Term.Rwt{z0, z1, z2})), Bk.Term.Tup{q, y, z}, e))

# What the readers read
# ---------------------

type UB<-s: Bk.Term, -o: List<&2, Word(8n)>> is Data:
  UB.nil{k: List<&2, Word(8n)>, u: List<&2, Word(8n)>, e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}} : Bk.Term}}
  UB.con{k: List<&2, Word(8n)>, w: Bk.Term, rest: Bk.Term, u: List<&2, Word(8n)>, x: Word(8n), o1: List<&2, Word(8n)>,
    e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}} : Bk.Term},
    ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, eo: {o == Con{x, o1} : List<&2, Word(8n)>},
    hw: {Pg.Program.unword(8n, w) == Some{x} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}}

def get_or(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{y}:
      y
    case None{}:
      d

def ub.con(+k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +u: List<&2, Word(8n)>, -x: List<&2, Word(8n)>, ok: Bool, mw: Maybe<&2, Word(8n)>, mr: Maybe<&2, List<&2, Word(8n)>>,
  eok: {Bool.and(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(u, Pg.Program.name.unit())) == ok : Bool}, ew: {Pg.Program.unword(8n, w) == mw : Maybe<&2, Word(8n)>}, er: {Pg.Program.unbytes(rest) == mr : Maybe<&2, List<&2, Word(8n)>>},
  h: {Pg.Program.unbytes.con(ok, mw, mr) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>:
  match ok mw mr:
    case True{} Some{+y} Some{+r}:
      UB.con{k, w, rest, u, y, r, {==}, K.and.l(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(u, Pg.Program.name.unit()), eok),
        Equal.sym(List<&2, Word(8n)>, Con{y, r}, x, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => get_or(List<&2, Word(8n)>, m, Nil{}), Some{Con{y, r}}, Some{x}, h)), ew, er}
    case True{} Some{_} None{}:
      K.ff(UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case True{} None{} _:
      K.ff(UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case False{} _ _:
      K.ff(UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))

type UW0<-s: Bk.Term> is Data:
  UW0{k: List<&2, Word(8n)>, u: List<&2, Word(8n)>, e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}} : Bk.Term}}

type UWS<-p: Nat, -s: Bk.Term> is Data:
  UWS{k: List<&2, Word(8n)>, bt: List<&2, Word(8n)>, u1: List<&2, Word(8n)>, w: Bk.Term, u2: List<&2, Word(8n)>,
    e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}} : Bk.Term},
    ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool}, x1: Word(p), hw: {Pg.Program.unword(p, w) == Some{x1} : Maybe<&2, Word(p)>}}

def uws.con(+p: Nat, +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w: Bk.Term, +u2: List<&2, Word(8n)>, -x: Word(1n+p), ok: Bool, mb: Maybe<&2, Bool>, mw: Maybe<&2, Word(p)>,
  eok: {Bool.and(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(u1, Pg.Program.name.unit())), Sd.Name.is_eq(u2, Pg.Program.name.unit())) == ok : Bool}, eb: {Pg.Program.unbit(bt) == mb : Maybe<&2, Bool>}, ew: {Pg.Program.unword(p, w) == mw : Maybe<&2, Word(p)>},
  h: {Pg.Program.unword.con(p, ok, mb, mw) == Some{x} : Maybe<&2, Word(1n+p)>}) -> UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>:
  match ok mb mw:
    case True{} Some{_} Some{+y}:
      UWS{k, bt, u1, w, u2, {==}, K.and.l(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(u1, Pg.Program.name.unit()), K.and.l(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(u1, Pg.Program.name.unit())), Sd.Name.is_eq(u2, Pg.Program.name.unit()), eok)), y, ew}
    case True{} Some{_} None{}:
      K.ff(UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case True{} None{} _:
      K.ff(UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case False{} _ _:
      K.ff(UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))

def ub(s: Bk.Term, -x: List<&2, Word(8n)>, h: {Pg.Program.unbytes(s) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> UB<s, x>:
  match s:
    case Bk.Term.Var{+s_0}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Ref{+s_0}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Ann{+s_0, +s_1}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Let{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Typ{+s_0}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Min{+s_0, +s_1}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.All{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Lam{+s_0, +s_1}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.App{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Sig{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{+a_0}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Ref{+a_0}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Ann{+a_0, +a_1}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Let{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Typ{+a_0}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Min{+a_0, +a_1}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.All{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Lam{+a_0, +a_1}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.App{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Sig{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Tup{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Prj{+a_0}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Enu{+a_0}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{+b_0}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Ref{+b_0}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Ann{+b_0, +b_1}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Let{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Typ{+b_0}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Min{+b_0, +b_1}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.All{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Lam{+b_0, +b_1}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.App{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Sig{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Tup{+q2, +w, +c}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                    case Bk.Quan.Q1{}:
                      match c:
                        case Bk.Term.Var{+c_0}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Ref{+c_0}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Ann{+c_0, +c_1}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Let{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Typ{+c_0}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Min{+c_0, +c_1}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.All{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Lam{+c_0, +c_1}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.App{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Sig{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Tup{+q3, +rest, +d}:
                          match q3:
                            case Bk.Quan.Q0{}:
                              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                            case Bk.Quan.Q1{}:
                              match d:
                                case Bk.Term.Var{+d_0}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Ref{+d_0}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Ann{+d_0, +d_1}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Let{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Typ{+d_0}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Min{+d_0, +d_1}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.All{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Lam{+d_0, +d_1}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.App{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Sig{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Tup{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Prj{+d_0}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Enu{+d_0}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Lab{+u}:
                                  ub.con(k, w, rest, u, x, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(u, Pg.Program.name.unit())), Pg.Program.unword(8n, w), Pg.Program.unbytes(rest), {==}, {==}, {==}, h)
                                case Bk.Term.Mat{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Efq{}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Eql{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Rfl{}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                                case Bk.Term.Rwt{+d_0, +d_1, +d_2}:
                                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                            case Bk.Quan.Q2{}:
                              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Prj{+c_0}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Enu{+c_0}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Lab{+c_0}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Mat{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Efq{}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Eql{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Rfl{}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                        case Bk.Term.Rwt{+c_0, +c_1, +c_2}:
                          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                    case Bk.Quan.Q2{}:
                      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Prj{+b_0}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Enu{+b_0}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Lab{+u}:
                  UB.nil{k, u, {==}}
                case Bk.Term.Mat{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Efq{}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Eql{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Rfl{}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
                case Bk.Term.Rwt{+b_0, +b_1, +b_2}:
                  K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Mat{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Efq{}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Eql{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Rfl{}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
            case Bk.Term.Rwt{+a_0, +a_1, +a_2}:
              K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
        case Bk.Quan.Q2{}:
          K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Prj{+s_0}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Enu{+s_0}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Lab{+s_0}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Mat{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Efq{}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Eql{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Rfl{}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))
    case Bk.Term.Rwt{+s_0, +s_1, +s_2}:
      K.ff(UB<s, x>, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Bool, m => K.Maybe.is(List<&2, Word(8n)>, m), None{}, Some{x}, h))

def uw0(s: Bk.Term, -x: Word(0n), h: {Pg.Program.unword(0n, s) == Some{x} : Maybe<&2, Word(0n)>}) -> UW0<s>:
  match s:
    case Bk.Term.Var{+s_0}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Ref{+s_0}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Ann{+s_0, +s_1}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Let{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Typ{+s_0}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Min{+s_0, +s_1}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.All{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Lam{+s_0, +s_1}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.App{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Sig{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{+a_0}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Ref{+a_0}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Ann{+a_0, +a_1}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Let{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Typ{+a_0}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Min{+a_0, +a_1}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.All{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Lam{+a_0, +a_1}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.App{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Sig{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Tup{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Prj{+a_0}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Enu{+a_0}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{+b_0}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Ref{+b_0}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Ann{+b_0, +b_1}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Let{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Typ{+b_0}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Min{+b_0, +b_1}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.All{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Lam{+b_0, +b_1}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.App{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Sig{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Tup{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Prj{+b_0}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Enu{+b_0}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Lab{+u}:
                  UW0{k, u, {==}}
                case Bk.Term.Mat{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Efq{}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Eql{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Rfl{}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
                case Bk.Term.Rwt{+b_0, +b_1, +b_2}:
                  K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Mat{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Efq{}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Eql{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Rfl{}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
            case Bk.Term.Rwt{+a_0, +a_1, +a_2}:
              K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
        case Bk.Quan.Q2{}:
          K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Prj{+s_0}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Enu{+s_0}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Lab{+s_0}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Mat{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Efq{}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Eql{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Rfl{}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))
    case Bk.Term.Rwt{+s_0, +s_1, +s_2}:
      K.ff(UW0<s>, Equal.cong(Maybe<&2, Word(0n)>, Bool, m => K.Maybe.is(Word(0n), m), None{}, Some{x}, h))

def uws(+p: Nat, s: Bk.Term, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, s) == Some{x} : Maybe<&2, Word(1n+p)>}) -> UWS<p, s>:
  match s:
    case Bk.Term.Var{+s_0}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Ref{+s_0}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Ann{+s_0, +s_1}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Let{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Typ{+s_0}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Min{+s_0, +s_1}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.All{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Lam{+s_0, +s_1}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.App{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Sig{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{+a_0}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Ref{+a_0}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Ann{+a_0, +a_1}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Let{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Typ{+a_0}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Min{+a_0, +a_1}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.All{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Lam{+a_0, +a_1}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.App{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Sig{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Tup{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Prj{+a_0}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Enu{+a_0}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{+b_0}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Ref{+b_0}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Ann{+b_0, +b_1}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Let{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Typ{+b_0}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Min{+b_0, +b_1}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.All{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Lam{+b_0, +b_1}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.App{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Sig{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Tup{+q2, +f, +g}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                    case Bk.Quan.Q1{}:
                      match f:
                        case Bk.Term.Var{+f_0}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Ref{+f_0}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Ann{+f_0, +f_1}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Let{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Typ{+f_0}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Min{+f_0, +f_1}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.All{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Lam{+f_0, +f_1}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.App{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Sig{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Tup{+q4, +e1, +e2}:
                          match q4:
                            case Bk.Quan.Q0{}:
                              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                            case Bk.Quan.Q1{}:
                              match e1:
                                case Bk.Term.Var{+e1_0}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Ref{+e1_0}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Ann{+e1_0, +e1_1}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Let{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Typ{+e1_0}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Min{+e1_0, +e1_1}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.All{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Lam{+e1_0, +e1_1}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.App{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Sig{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Tup{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Prj{+e1_0}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Enu{+e1_0}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Lab{+bt}:
                                  match e2:
                                    case Bk.Term.Var{+e2_0}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Ref{+e2_0}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Ann{+e2_0, +e2_1}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Let{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Typ{+e2_0}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Min{+e2_0, +e2_1}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.All{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Lam{+e2_0, +e2_1}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.App{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Sig{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Tup{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Prj{+e2_0}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Enu{+e2_0}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Lab{+u1}:
                                      match g:
                                        case Bk.Term.Var{+g_0}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Ref{+g_0}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Ann{+g_0, +g_1}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Let{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Typ{+g_0}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Min{+g_0, +g_1}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.All{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Lam{+g_0, +g_1}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.App{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Sig{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Tup{+q5, +w, +f2}:
                                          match q5:
                                            case Bk.Quan.Q0{}:
                                              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                            case Bk.Quan.Q1{}:
                                              match f2:
                                                case Bk.Term.Var{+f2_0}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Ref{+f2_0}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Ann{+f2_0, +f2_1}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Let{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Typ{+f2_0}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Min{+f2_0, +f2_1}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.All{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Lam{+f2_0, +f2_1}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.App{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Sig{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Tup{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Prj{+f2_0}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Enu{+f2_0}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Lab{+u2}:
                                                  uws.con(p, k, bt, u1, w, u2, x, Bool.and(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(u1, Pg.Program.name.unit())), Sd.Name.is_eq(u2, Pg.Program.name.unit())), Pg.Program.unbit(bt), Pg.Program.unword(p, w), {==}, {==}, {==}, h)
                                                case Bk.Term.Mat{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Efq{}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Eql{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Rfl{}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                                case Bk.Term.Rwt{+f2_0, +f2_1, +f2_2}:
                                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                            case Bk.Quan.Q2{}:
                                              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Prj{+g_0}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Enu{+g_0}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Lab{+g_0}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Mat{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Efq{}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Eql{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Rfl{}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                        case Bk.Term.Rwt{+g_0, +g_1, +g_2}:
                                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Mat{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Efq{}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Eql{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Rfl{}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                    case Bk.Term.Rwt{+e2_0, +e2_1, +e2_2}:
                                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Mat{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Efq{}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Eql{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Rfl{}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                                case Bk.Term.Rwt{+e1_0, +e1_1, +e1_2}:
                                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                            case Bk.Quan.Q2{}:
                              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Prj{+f_0}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Enu{+f_0}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Lab{+f_0}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Mat{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Efq{}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Eql{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Rfl{}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                        case Bk.Term.Rwt{+f_0, +f_1, +f_2}:
                          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                    case Bk.Quan.Q2{}:
                      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Prj{+b_0}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Enu{+b_0}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Lab{+b_0}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Mat{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Efq{}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Eql{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Rfl{}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
                case Bk.Term.Rwt{+b_0, +b_1, +b_2}:
                  K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Mat{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Efq{}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Eql{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Rfl{}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
            case Bk.Term.Rwt{+a_0, +a_1, +a_2}:
              K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
        case Bk.Quan.Q2{}:
          K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Prj{+s_0}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Enu{+s_0}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Lab{+s_0}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Mat{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Efq{}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Eql{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Rfl{}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))
    case Bk.Term.Rwt{+s_0, +s_1, +s_2}:
      K.ff(UWS<p, s>, Equal.cong(Maybe<&2, Word(1n+p)>, Bool, m => K.Maybe.is(Word(1n+p), m), None{}, Some{x}, h))

# Pairs at a pair type of Q1
# --------------------------

type At1<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -A: Bk.Term, -B: Bk.Term> is Data:
  At1{eq: {q == Bk.Quan.Q1{} : Bk.Quan}, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>}

def at1.same(+ds: List<&2, Bk.Def>, -q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +A: Bk.Term, +B: Bk.Term, +A1: Bk.Term, +B1: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A1>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B1, a)>, s: RC.SameSig<ds, q, A1, B1, Bk.Quan.Q1{}, A, B>) -> At1<ds, q, a, b, A, B>:
  match s:
    case RC.SameSig{eq, cA, cB}:
      At1{eq, RW.at_conv(ds, a, A1, A, pa, cA), RW.at_conv(ds, b, Ev.Term.inst(B1, a), Ev.Term.inst(B, a), pb, TD.ConvD.subst(ds, B1, B, cB, Con{a, Nil{}}, 0n))}

def at1.of(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, c: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, x: RW.TupAt<ds, q, a, b, T>) -> At1<ds, q, a, b, A, B>:
  match x:
    case RW.TupAt{+A1, +B1, pa, pb, c1}:
      at1.same(ds, q, a, b, A, B, A1, B1, pa, pb, RC.same_sig(ds, q, A1, B1, Bk.Quan.Q1{}, A, B, RC.conv(ds, Bk.Term.Sig{q, A1, B1}, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, TD.ConvD.sym(ds, T, Bk.Term.Sig{q, A1, B1}, c1), c)))

# a pair typed at a type that converts with a pair type of Q1 is of Q1, with parts at its parts
def at1(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, pt: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>, c: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>) -> At1<ds, q, a, b, A, B>:
  at1.of(ds, q, a, b, T, A, B, c, RW.tup_at(ds, T, q, a, b, RG.gen(ds, Nil{}, Bk.Term.Tup{q, a, b}, T, pt, T, {==})))

def fix_lab(+k: List<&2, Word(8n)>) -> Fix(Bk.Term.Lab{k}):
  {==}

def fix_tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, eq: {q == Bk.Quan.Q1{} : Bk.Quan}, ea: Fix(a), eb: Fix(b)) -> Fix(Bk.Term.Tup{q, a, b}):
  %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, eq) : {B.Term.whole(By.nf(Bk.Term.Tup{_, a, b})) == By.nf(Bk.Term.Tup{_, a, b}) : Bk.Term}
  %Equal.sym(Bk.Term, B.Term.whole(By.nf(a)), By.nf(a), ea) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, B.Term.whole(By.nf(b))} == Bk.Term.Tup{Bk.Quan.Q1{}, By.nf(a), By.nf(b)} : Bk.Term}
  %Equal.sym(Bk.Term, B.Term.whole(By.nf(b)), By.nf(b), eb) : {Bk.Term.Tup{Bk.Quan.Q1{}, By.nf(a), _} == Bk.Term.Tup{Bk.Quan.Q1{}, By.nf(a), By.nf(b)} : Bk.Term}
  {==}

def fix_eq(-w: Bk.Term, +t: Bk.Term, ex: {w == t : Bk.Term}, f: Fix(t)) -> Fix(w):
  (%Equal.sym(Bk.Term, w, t, ex) : {B.Term.whole(By.nf(_)) == By.nf(_) : Bk.Term}; f)

def fix_lab_eq(+a: Bk.Term, +k: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(a)) == Bk.Term.Lab{k} : Bk.Term}) -> Fix(a):
  fix_eq(a, Bk.Term.Lab{k}, lab_of(a, k, e), fix_lab(k))

# the type of the fields of a constructor is a pair type of Q1
type Top<-T: Bk.Term> is Data:
  Top{A: Bk.Term, B: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}}

def top.arm(-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, -X: Bk.Term, x: SM.Arm<ds, T, k, X>) -> Top<T>:
  match x:
    case SM.Arm{+A, +B, eT, _, _}:
      Top{A, B, eT}

def top.none(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, e: {Sw.Type.arm(bk, T, k) == m : Maybe<Bk.Term>}, h: {Sw.Type.none(m) == True{} : Bool}) -> Top<T>:
  match m:
    case None{}:
      K.ff(Top<T>, h)
    case Some{+X}:
      top.arm(ds, T, k, X, SM.arm(T, ds, live, bk, sub, k, X, e))

def top(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, h: {Sw.Type.none(Sw.Type.arm(bk, T, k)) == True{} : Bool}) -> Top<T>:
  top.none(Sw.Type.arm(bk, T, k), ds, live, bk, sub, T, k, {==}, h)

def at1.eq(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -A: Bk.Term, -B: Bk.Term, x: At1<ds, q, a, b, A, B>) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match x:
    case At1{eq, _, _}:
      eq

# a pair typed at T, a pair type of Q1, is of Q1
def q1_top(+ds: List<&2, Bk.Def>, +T: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, pt: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>, x: Top<T>) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match x:
    case Top{+A, +B, eT}:
      at1.eq(ds, q, a, b, A, B, at1(ds, q, a, b, T, A, B, pt, RW.eq_conv(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, eT)))

# a pair typed at a type that converts with a pair type of Q1 is fixed where its parts are
def pair_fix.at(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -A: Bk.Term, -B: Bk.Term, x: At1<ds, q, a, b, A, B>, ka: @pa: TD.TypedD<ds, Nil{}, a, A> -> Fix(a), kb: @pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)> -> Fix(b)) -> Fix(Bk.Term.Tup{q, a, b}):
  match x:
    case At1{eq, pa, pb}:
      fix_tup(q, a, b, eq, ka(pa), kb(pb))

def pair_fix(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, pt: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>, c: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, ka: @pa: TD.TypedD<ds, Nil{}, a, A> -> Fix(a), kb: @pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)> -> Fix(b)) -> Fix(Bk.Term.Tup{q, a, b}):
  pair_fix.at(ds, q, a, b, A, B, at1(ds, q, a, b, T, A, B, pt, c), ka, kb)

# the label a, read as the name k, which is the name j
def lab_is(+a: Bk.Term, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(a)) == Bk.Term.Lab{k} : Bk.Term}, ek: {Sd.Name.is_eq(k, j) == True{} : Bool}) -> {Bk.Term.Lab{j} == a : Bk.Term}:
  Equal.sym(Bk.Term, a, Bk.Term.Lab{j}, Equal.trans(Bk.Term, a, Bk.Term.Lab{k}, Bk.Term.Lab{j}, lab_of(a, k, e), Equal.cong(List<&2, Word(8n)>, Bk.Term, s => Bk.Term.Lab{s}, k, j, Np.name.eq(k, j, ek))))

# the field of type G, closed, after a first field f
def at_closed(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +t: Bk.Term, +G: Bk.Term, +f: Bk.Term, kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, t, Ev.Term.inst(G, f)>) -> TD.TypedD<ds, Nil{}, t, Sw.Type.form(bk, G)>:
  RW.at_conv(ds, t, G, Sw.Type.form(bk, G), (%Equal.sym(Bk.Term, G, Ev.Term.subst(G, Con{f, Nil{}}, 0n), MS.closed_any(G, Con{f, Nil{}}, 0n, kG)) : TD.TypedD<ds, Nil{}, t, _>; p), SM.form(ds, live, bk, sub, G))

# Words
# -----

def word0.tup(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, hT: {Sw.Type.none(Sw.Type.arm(bk, T, Pg.Program.name.wnil())) == True{} : Bool}, +k: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, z: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}>) -> Fix(w):
  match z:
    case TupOf{+q0, +a, +b, +ex, _, ea, eb}:
      fix_eq(w, Bk.Term.Tup{q0, a, b}, ex, fix_tup(q0, a, b, q1_top(ds, T, q0, a, b, (%ex : TD.TypedD<ds, Nil{}, _, T>; pw), top(ds, live, bk, sub, T, Pg.Program.name.wnil(), hT)), fix_lab_eq(a, k, ea), fix_lab_eq(b, u, eb)))

def word0.of(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, hT: {Sw.Type.none(Sw.Type.arm(bk, T, Pg.Program.name.wnil())) == True{} : Bool}, y: UW0<B.Term.whole(By.nf(w))>) -> Fix(w):
  match y:
    case UW0{+k, +u, e}:
      word0.tup(ds, live, bk, sub, w, T, pw, hT, k, u, tup_of(w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}, e))

def WordRec(p: Nat, ds: List<&2, Bk.Def>, bk: List<&2, Bk.Def>) -> Type:
  @+w0: Bk.Term -> @+T0: Bk.Term -> @pw0: TD.TypedD<ds, Nil{}, w0, T0> -> @hT0: {Sw.Word.is_type(p, bk, T0) == True{} : Bool} -> @x1: Word(p) -> @h1: {Pg.Program.unword(p, B.Term.whole(By.nf(w0))) == Some{x1} : Maybe<&2, Word(p)>} -> Fix(w0)

def words.s3(+p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +F: Bk.Term, +G: Bk.Term,
  hb: {Sw.Bit.is_type(bk, Sw.Type.form(bk, F)) == True{} : Bool}, hr: {Sw.Word.is_type(p, bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +E: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Pg.Program.name.wcon()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>, cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}>, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool},
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool}, +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>},
  +q1: Bk.Quan, +a1: Bk.Term, +r1: Bk.Term, +ex1: {w == Bk.Term.Tup{q1, a1, r1} : Bk.Term}, +ea1: {B.Term.whole(By.nf(a1)) == Bk.Term.Lab{k} : Bk.Term},
  +q2: Bk.Quan, +c1: Bk.Term, +c2: Bk.Term, +ex2: {r1 == Bk.Term.Tup{q2, c1, c2} : Bk.Term},
  z3: TupOf<c1, Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}>, z4: TupOf<c2, Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match z3 z4:
    case TupOf{+q3, +d1, +d2, +ex3, _, ed1, ed2} TupOf{+q4, +w0, +d3, +ex4, _, +ew0, ed3}:
      fix_eq(w, Bk.Term.Tup{q1, a1, r1}, ex1, pair_fix(ds, q1, a1, r1, T, A, B, (%ex1 : TD.TypedD<ds, Nil{}, _, T>; pw), RW.eq_conv(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, eT),
        pa => fix_lab_eq(a1, k, ea1),
        pr => fix_eq(r1, Bk.Term.Tup{q2, c1, c2}, ex2, pair_fix(ds, q2, c1, c2, Ev.Term.inst(B, a1), F, C, (%ex2 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(B, a1)>; pr),
          (%lab_is(a1, k, Pg.Program.name.wcon(), ea1, ek) : TD.ConvD<ds, Ev.Term.inst(B, _), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>; cB),
          pc1 => fix_eq(c1, Bk.Term.Tup{q3, d1, d2}, ex3, fix_tup(q3, d1, d2,
            q1_top(ds, Sw.Type.form(bk, F), q3, d1, d2, RW.at_conv(ds, Bk.Term.Tup{q3, d1, d2}, F, Sw.Type.form(bk, F), (%ex3 : TD.TypedD<ds, Nil{}, _, F>; pc1), SM.form(ds, live, bk, sub, F)),
              top(ds, live, bk, sub, Sw.Type.form(bk, F), Pg.Program.name.true(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, Sw.Type.form(bk, F), Pg.Program.name.true())), Sw.Type.none(Sw.Type.arm(bk, Sw.Type.form(bk, F), Pg.Program.name.false())), hb))),
            fix_lab_eq(d1, bt, ed1), fix_lab_eq(d2, u1, ed2))),
          pc2 => fix_eq(c2, Bk.Term.Tup{q4, w0, d3}, ex4, pair_fix(ds, q4, w0, d3, Ev.Term.inst(C, c1), Ev.Term.inst(G, c1), Ev.Term.subst(E, Con{c1, Nil{}}, 1n), (%ex4 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(C, c1)>; pc2),
            TD.ConvD.subst(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{c1, Nil{}}, 0n),
            pw0 => rec(w0, Sw.Type.form(bk, G), at_closed(ds, live, bk, sub, w0, G, c1, kG, pw0), hr, x1, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(w0)), w1, ew0) : {Pg.Program.unword(p, _) == Some{x1} : Maybe<&2, Word(p)>}; hw)),
            pd => fix_lab_eq(d3, u2, ed3)))))))

def words.s2(+p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +F: Bk.Term, +G: Bk.Term,
  hb: {Sw.Bit.is_type(bk, Sw.Type.form(bk, F)) == True{} : Bool}, hr: {Sw.Word.is_type(p, bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +E: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Pg.Program.name.wcon()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>, cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}>, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool},
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool}, +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>},
  +q1: Bk.Quan, +a1: Bk.Term, +r1: Bk.Term, +ex1: {w == Bk.Term.Tup{q1, a1, r1} : Bk.Term}, +ea1: {B.Term.whole(By.nf(a1)) == Bk.Term.Lab{k} : Bk.Term},
  z2: TupOf<r1, Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}}>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match z2:
    case TupOf{+q2, +c1, +c2, +ex2, _, ec1, ec2}:
      words.s3(p, ds, live, bk, sub, w, T, pw, F, G, hb, hr, A, B, C, E, eT, cB, cC, kG, k, bt, u1, w1, u2, ek, x1, hw, q1, a1, r1, ex1, ea1, q2, c1, c2, ex2,
        tup_of(c1, Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}, ec1), tup_of(c2, Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}, ec2), rec)

def words.s1(+p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +F: Bk.Term, +G: Bk.Term,
  hb: {Sw.Bit.is_type(bk, Sw.Type.form(bk, F)) == True{} : Bool}, hr: {Sw.Word.is_type(p, bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool}, +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>},
  z1: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}}}>, x: SM.Pair2<ds, T, Pg.Program.name.wcon(), F, G>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match z1 x:
    case TupOf{+q1, +a1, +r1, +ex1, _, +ea1, er1} SM.Pair2{+A, +B, +C, +E, eT, _, cB, cC, _, +kG, _}:
      words.s2(p, ds, live, bk, sub, w, T, pw, F, G, hb, hr, A, B, C, E, eT, cB, cC, kG, k, bt, u1, w1, u2, ek, x1, hw, q1, a1, r1, ex1, ea1,
        tup_of(r1, Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}}, er1), rec)

def words.two(xm: Maybe<&2, Sw.Two>, +p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>,
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())) == xm : Maybe<&2, Sw.Two>}, hb: {Sw.Word.bit(bk, xm) == True{} : Bool}, hr: {Sw.Word.is_type(p, bk, Sw.Word.rest(bk, xm)) == True{} : Bool},
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool}, +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>},
  z1: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}}}>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match xm:
    case None{}:
      K.ff(Fix(w), hb)
    case Some{Sw.Two{+F, +G}}:
      words.s1(p, ds, live, bk, sub, w, T, pw, F, G, hb, hr, k, bt, u1, w1, u2, ek, x1, hw, z1, SM.pair2(ds, live, bk, sub, T, Pg.Program.name.wcon(), F, G, ex), rec)

def words.of(+p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +hT: {Sw.Word.is_type(1n+p, bk, T) == True{} : Bool}, y: UWS<p, B.Term.whole(By.nf(w))>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match y:
    case UWS{+k, +bt, +u1, +w1, +u2, e, +ek, +x1, hw}:
      words.two(Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())), p, ds, live, bk, sub, w, T, pw, {==},
        K.and.l(Sw.Word.bit(bk, Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon()))), Sw.Word.is_type(p, bk, Sw.Word.rest(bk, Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())))), hT),
        K.and.r(Sw.Word.bit(bk, Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon()))), Sw.Word.is_type(p, bk, Sw.Word.rest(bk, Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())))), hT),
        k, bt, u1, w1, u2, ek, x1, hw,
        tup_of(w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}}}, e), rec)

# a word typed at a type that Sw.Word.is_type passes is read, where its whole is, unchanged
def word_fix(n: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, hT: {Sw.Word.is_type(n, bk, T) == True{} : Bool}, -x: Word(n), h: {Pg.Program.unword(n, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(n)>}) -> Fix(w):
  match n:
    case 0n:
      word0.of(ds, live, bk, sub, w, T, pw, hT, uw0(B.Term.whole(By.nf(w)), x, h))
    case 1n++p:
      words.of(p, ds, live, bk, sub, w, T, pw, hT, uws(p, B.Term.whole(By.nf(w)), x, h), w0 => T0 => pw0 => hT0 => x1 => h1 => word_fix(p, ds, live, bk, sub, w0, T0, pw0, hT0, x1, h1))

# Bytes
# -----

def nil_fix.tup(+ds: List<&2, Bk.Def>, +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, x: Top<T>, +k: List<&2, Word(8n)>, +ulab: List<&2, Word(8n)>, z: TupOf<u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}>) -> Fix(u):
  match z:
    case TupOf{+q0, +a, +b, +ex, _, ea, eb}:
      fix_eq(u, Bk.Term.Tup{q0, a, b}, ex, fix_tup(q0, a, b, q1_top(ds, T, q0, a, b, (%ex : TD.TypedD<ds, Nil{}, _, T>; pu), x), fix_lab_eq(a, k, ea), fix_lab_eq(b, ulab, eb)))

def nil_fix(+ds: List<&2, Bk.Def>, +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, x: Top<T>, +k: List<&2, Word(8n)>, +ulab: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}} : Bk.Term}) -> Fix(u):
  nil_fix.tup(ds, u, T, pu, x, k, ulab, tup_of(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}, e))

def BytesRec(o1: List<&2, Word(8n)>, ds: List<&2, Bk.Def>, bk: List<&2, Bk.Def>) -> Type:
  @+u0: Bk.Term -> @+D0: Bk.Term -> @pu0: TD.TypedD<ds, Nil{}, u0, D0> -> @hD0: {Sw.Bytes.is_type(bk, D0) == True{} : Bool} -> @h0: {Pg.Program.unbytes(B.Term.whole(By.nf(u0))) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>} -> Fix(u0)

def con_fix.s3(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +F: Bk.Term, +G: Bk.Term,
  hwF: {Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)) == True{} : Bool}, hbG: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +E: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Pg.Program.name.con()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>, cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}>, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  +q1: Bk.Quan, +a1: Bk.Term, +r1: Bk.Term, +ex1: {u == Bk.Term.Tup{q1, a1, r1} : Bk.Term}, +ea1: {B.Term.whole(By.nf(a1)) == Bk.Term.Lab{k} : Bk.Term},
  +q2: Bk.Quan, +w0: Bk.Term, +c2: Bk.Term, +ex2: {r1 == Bk.Term.Tup{q2, w0, c2} : Bk.Term}, +ew0: {B.Term.whole(By.nf(w0)) == w : Bk.Term},
  z3: TupOf<c2, Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match z3:
    case TupOf{+q3, +rest0, +d3, +ex3, _, +erest0, ed3}:
      fix_eq(u, Bk.Term.Tup{q1, a1, r1}, ex1, pair_fix(ds, q1, a1, r1, T, A, B, (%ex1 : TD.TypedD<ds, Nil{}, _, T>; pu), RW.eq_conv(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, eT),
        pa => fix_lab_eq(a1, k, ea1),
        pr => fix_eq(r1, Bk.Term.Tup{q2, w0, c2}, ex2, pair_fix(ds, q2, w0, c2, Ev.Term.inst(B, a1), F, C, (%ex2 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(B, a1)>; pr),
          (%lab_is(a1, k, Pg.Program.name.con(), ea1, ek) : TD.ConvD<ds, Ev.Term.inst(B, _), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>; cB),
          pw0 => word_fix(8n, ds, live, bk, sub, w0, Sw.Type.form(bk, F), RW.at_conv(ds, w0, F, Sw.Type.form(bk, F), pw0, SM.form(ds, live, bk, sub, F)), hwF, x8, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(w0)), w, ew0) : {Pg.Program.unword(8n, _) == Some{x8} : Maybe<&2, Word(8n)>}; hw)),
          pc2 => fix_eq(c2, Bk.Term.Tup{q3, rest0, d3}, ex3, pair_fix(ds, q3, rest0, d3, Ev.Term.inst(C, w0), Ev.Term.inst(G, w0), Ev.Term.subst(E, Con{w0, Nil{}}, 1n), (%ex3 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(C, w0)>; pc2),
            TD.ConvD.subst(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{w0, Nil{}}, 0n),
            prest0 => rec(rest0, Sw.Type.form(bk, G), at_closed(ds, live, bk, sub, rest0, G, w0, kG, prest0), hbG, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(rest0)), rest, erest0) : {Pg.Program.unbytes(_) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}; hr)),
            pd3 => fix_lab_eq(d3, ulab, ed3)))))))

def con_fix.s2(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +F: Bk.Term, +G: Bk.Term,
  hwF: {Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)) == True{} : Bool}, hbG: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +E: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}, cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Pg.Program.name.con()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>, cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}>, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  +q1: Bk.Quan, +a1: Bk.Term, +r1: Bk.Term, +ex1: {u == Bk.Term.Tup{q1, a1, r1} : Bk.Term}, +ea1: {B.Term.whole(By.nf(a1)) == Bk.Term.Lab{k} : Bk.Term},
  z2: TupOf<r1, Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match z2:
    case TupOf{+q2, +w0, +c2, +ex2, _, +ew0, ec2}:
      con_fix.s3(ds, live, bk, sub, u, T, pu, F, G, hwF, hbG, A, B, C, E, eT, cB, cC, kG, k, w, rest, ulab, x8, o1, ek, hw, hr, q1, a1, r1, ex1, ea1, q2, w0, c2, ex2, ew0,
        tup_of(c2, Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}, ec2), rec)

def con_fix.s1(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +F: Bk.Term, +G: Bk.Term,
  hwF: {Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)) == True{} : Bool}, hbG: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>, +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  z1: TupOf<u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}>, x: SM.Pair2<ds, T, Pg.Program.name.con(), F, G>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match z1 x:
    case TupOf{+q1, +a1, +r1, +ex1, _, +ea1, er1} SM.Pair2{+A, +B, +C, +E, eT, _, cB, cC, _, +kG, _}:
      con_fix.s2(ds, live, bk, sub, u, T, pu, F, G, hwF, hbG, A, B, C, E, eT, cB, cC, kG, k, w, rest, ulab, x8, o1, ek, hw, hr, q1, a1, r1, ex1, ea1,
        tup_of(r1, Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}, er1), rec)

def con_fix(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +F: Bk.Term, +G: Bk.Term,
  hwF: {Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)) == True{} : Bool}, hbG: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, G)) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  x: SM.Pair2<ds, T, Pg.Program.name.con(), F, G>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  con_fix.s1(ds, live, bk, sub, u, T, pu, F, G, hwF, hbG, k, w, rest, ulab, x8, o1, ek, hw, hr,
    tup_of(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}, e), x, rec)

def list_is_con(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def list_tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def bytes.two(xm: Maybe<&2, Sw.Two>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Sw.Bytes.is_type(bk, D) == True{} : Bool},
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())) == xm : Maybe<&2, Sw.Two>}, +hc: {Sw.Bytes.con(bk, xm, D) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match xm:
    case None{}:
      K.ff(Fix(u), hc)
    case Some{Sw.Two{+F, +G}}:
      con_fix(ds, live, bk, sub, u, D, pu, F, G,
        K.and.l(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Sw.Term.is_eq(Sw.Type.form(bk, G), D), hc),
        (%Equal.sym(Bk.Term, Sw.Type.form(bk, G), D, ST.term.eq(Sw.Type.form(bk, G), D, K.and.r(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Sw.Term.is_eq(Sw.Type.form(bk, G), D), hc))) : {Sw.Bytes.is_type(bk, _) == True{} : Bool}; hD),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr, SM.pair2(ds, live, bk, sub, D, Pg.Program.name.con(), F, G, ex), rec)

def bytes.of_nil(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Sw.Bytes.is_type(bk, D) == True{} : Bool}, y: UB<B.Term.whole(By.nf(u)), Nil{}>) -> Fix(u):
  match y:
    case UB.nil{+k, +ulab, e}:
      nil_fix(ds, u, D, pu, top(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil())), Sw.Bytes.con(bk, Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), D), hD)), k, ulab, e)
    case UB.con{_, _, _, _, +x8, +o1, _, _, eo, _, _}:
      K.ff(Fix(u), Equal.cong(List<&2, Word(8n)>, Bool, xs => list_is_con(Word(8n), xs), Nil{}, Con{x8, o1}, eo))

def bytes.of_con(+x0: Word(8n), +o0: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Sw.Bytes.is_type(bk, D) == True{} : Bool}, y: UB<B.Term.whole(By.nf(u)), Con{x0, o0}>, rec: BytesRec(o0, ds, bk)) -> Fix(u):
  match y:
    case UB.nil{+k, +ulab, e}:
      nil_fix(ds, u, D, pu, top(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil())), Sw.Bytes.con(bk, Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), D), hD)), k, ulab, e)
    case UB.con{+k, +w, +rest, +ulab, +x8, +o1, e, +ek, eo, hw, hr}:
      bytes.two(Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), ds, live, bk, sub, u, D, pu, hD, {==},
        K.and.r(Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil())), Sw.Bytes.con(bk, Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), D), hD),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr,
        (%Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => list_tail(Word(8n), xs), Con{x0, o0}, Con{x8, o1}, eo) : BytesRec(_, ds, bk); rec))

# bytes typed at a type that Sw.Bytes.is_type passes are read, where their whole is, unchanged
def bytes_fix(o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Sw.Bytes.is_type(bk, D) == True{} : Bool}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Fix(u):
  match o:
    case Nil{}:
      bytes.of_nil(ds, live, bk, sub, u, D, pu, hD, ub(B.Term.whole(By.nf(u)), Nil{}, h))
    case Con{+x0, +o0}:
      bytes.of_con(x0, o0, ds, live, bk, sub, u, D, pu, hD, ub(B.Term.whole(By.nf(u)), Con{x0, o0}, h), u0 => D0 => pu0 => hD0 => h0 => bytes_fix(o0, ds, live, bk, sub, u0, D0, pu0, hD0, h0))

# Labels at enums
# ---------------

def has_lab.enu(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +ks0: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, +js0: List<&2, List<&2, Word(8n)>>, ek: {Th.Names.has(ks0, j) == True{} : Bool}, w: {Th.Names.within(ks0, js0) == True{} : Bool}, s: RC.SameEnu<ds, js0, ks>) -> {Th.Names.has(ks, j) == True{} : Bool}:
  match s:
    case RC.SameEnu{e}:
      RF.has_within(ks0, ks, j, (%e : {Th.Names.within(ks0, _) == True{} : Bool}; w), ek)

def has_lab.fit(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +A: Bk.Term, +ks0: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, ek: {Th.Names.has(ks0, j) == True{} : Bool}, cA: TD.ConvD<ds, A, Bk.Term.Enu{ks}>, x: RF.FitEnu<ds, A, ks0>) -> {Th.Names.has(ks, j) == True{} : Bool}:
  match x:
    case RF.FitEnu{+js0, cA0, w}:
      has_lab.enu(ds, j, ks0, ks, js0, ek, w, RC.same_enu(ds, js0, ks, RC.conv(ds, Bk.Term.Enu{js0}, A, Bk.Term.Enu{ks}, TD.ConvD.sym(ds, A, Bk.Term.Enu{js0}, cA0), cA)))

def has_lab.gen(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +A: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, cA: TD.ConvD<ds, A, Bk.Term.Enu{ks}>, x: RG.Typed<ds, Nil{}, Bk.Term.Lab{j}, A>) -> {Th.Names.has(ks, j) == True{} : Bool}:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLab{+ks0, ek, eU}:
          has_lab.fit(ds, j, A, ks0, ks, ek, cA, RF.fit_enu(ds, U, A, fit, U, {==}, ks0, RW.eq_conv(ds, U, Bk.Term.Enu{ks0}, eU)))

def has_lab(+ds: List<&2, Bk.Def>, +j: List<&2, Word(8n)>, +A: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, pa: TD.TypedD<ds, Nil{}, Bk.Term.Lab{j}, A>, cA: TD.ConvD<ds, A, Bk.Term.Enu{ks}>) -> {Th.Names.has(ks, j) == True{} : Bool}:
  has_lab.gen(ds, j, A, ks, cA, RG.gen(ds, Nil{}, Bk.Term.Lab{j}, A, pa, A, {==}))

# Closed terms under shift, substitution and reduction
# ----------------------------------------------------

def shift_closed.var(b: Bool, +i: Nat, +d: Nat, +n: Nat, +h: {Nat.is_lt(i, n) == True{} : Bool}) -> {Nat.is_lt(Ev.Term.shift.at(b, i, d), Nat.add(n, d)) == True{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(n, d)), Sb.lt_add(i, n, d, Equal.sym(Bool, Nat.is_lt(i, n), True{}, h)))
    case False{}:
      %MS.lt_cancel(i, n, d) : {_ == True{} : Bool}
      h

def shift_closed(t: Bk.Term, +d: Nat, +k: Nat, +n: Nat, +ht: {Th.Term.is_closed(t, n) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Term.shift(t, d, k), Nat.add(n, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      shift_closed.var(Nat.is_lt(i, k), i, d, n, ht)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(x, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(T, d, k), Nat.add(n, d)),
        shift_closed(x, d, k, n, K.and.l(Th.Term.is_closed(x, n), Th.Term.is_closed(T, n), ht)),
        shift_closed(T, d, k, n, K.and.r(Th.Term.is_closed(x, n), Th.Term.is_closed(T, n), ht)))
    case Bk.Term.Let{_, +v, +f}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(v, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(f, d, 1n+k), 1n+Nat.add(n, d)),
        shift_closed(v, d, k, n, K.and.l(Th.Term.is_closed(v, n), Th.Term.is_closed(f, 1n+n), ht)),
        shift_closed(f, d, 1n+k, 1n+n, K.and.r(Th.Term.is_closed(v, n), Th.Term.is_closed(f, 1n+n), ht)))
    case Bk.Term.Typ{+q}:
      shift_closed(q, d, k, n, ht)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(a, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(b, d, k), Nat.add(n, d)),
        shift_closed(a, d, k, n, K.and.l(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)),
        shift_closed(b, d, k, n, K.and.r(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(A, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(B, d, 1n+k), 1n+Nat.add(n, d)),
        shift_closed(A, d, k, n, K.and.l(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)),
        shift_closed(B, d, 1n+k, 1n+n, K.and.r(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)))
    case Bk.Term.Lam{_, +f}:
      shift_closed(f, d, 1n+k, 1n+n, ht)
    case Bk.Term.App{_, +f, +x}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(f, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(x, d, k), Nat.add(n, d)),
        shift_closed(f, d, k, n, K.and.l(Th.Term.is_closed(f, n), Th.Term.is_closed(x, n), ht)),
        shift_closed(x, d, k, n, K.and.r(Th.Term.is_closed(f, n), Th.Term.is_closed(x, n), ht)))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(A, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(B, d, 1n+k), 1n+Nat.add(n, d)),
        shift_closed(A, d, k, n, K.and.l(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)),
        shift_closed(B, d, 1n+k, 1n+n, K.and.r(Th.Term.is_closed(A, n), Th.Term.is_closed(B, 1n+n), ht)))
    case Bk.Term.Tup{_, +a, +b}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(a, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(b, d, k), Nat.add(n, d)),
        shift_closed(a, d, k, n, K.and.l(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)),
        shift_closed(b, d, k, n, K.and.r(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), ht)))
    case Bk.Term.Prj{+h}:
      shift_closed(h, d, k, n, ht)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      K.and.i(Th.Term.is_closed(Ev.Term.shift(h, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(m, d, k), Nat.add(n, d)),
        shift_closed(h, d, k, n, K.and.l(Th.Term.is_closed(h, n), Th.Term.is_closed(m, n), ht)),
        shift_closed(m, d, k, n, K.and.r(Th.Term.is_closed(h, n), Th.Term.is_closed(m, n), ht)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +hbT = K.and.l(Bool.and(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n)), Th.Term.is_closed(T, n), ht)
      K.and.i(Bool.and(Th.Term.is_closed(Ev.Term.shift(a, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(b, d, k), Nat.add(n, d))), Th.Term.is_closed(Ev.Term.shift(T, d, k), Nat.add(n, d)),
        K.and.i(Th.Term.is_closed(Ev.Term.shift(a, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(b, d, k), Nat.add(n, d)),
          shift_closed(a, d, k, n, K.and.l(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), hbT)),
          shift_closed(b, d, k, n, K.and.r(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n), hbT))),
        shift_closed(T, d, k, n, K.and.r(Bool.and(Th.Term.is_closed(a, n), Th.Term.is_closed(b, n)), Th.Term.is_closed(T, n), ht)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +heP = K.and.l(Bool.and(Th.Term.is_closed(e, n), Th.Term.is_closed(P, 2n+n)), Th.Term.is_closed(f, n), ht)
      K.and.i(Bool.and(Th.Term.is_closed(Ev.Term.shift(e, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(P, d, 2n+k), 2n+Nat.add(n, d))), Th.Term.is_closed(Ev.Term.shift(f, d, k), Nat.add(n, d)),
        K.and.i(Th.Term.is_closed(Ev.Term.shift(e, d, k), Nat.add(n, d)), Th.Term.is_closed(Ev.Term.shift(P, d, 2n+k), 2n+Nat.add(n, d)),
          shift_closed(e, d, k, n, K.and.l(Th.Term.is_closed(e, n), Th.Term.is_closed(P, 2n+n), heP)),
          shift_closed(P, d, 2n+k, 2n+n, K.and.r(Th.Term.is_closed(e, n), Th.Term.is_closed(P, 2n+n), heP))),
        shift_closed(f, d, k, n, K.and.r(Bool.and(Th.Term.is_closed(e, n), Th.Term.is_closed(P, 2n+n)), Th.Term.is_closed(f, n), ht)))

def subst1_closed.var(+i: Nat, +x: Bk.Term, +k: Nat, +d: Nat, w: MS.Tri<i, k>, +ht: {Nat.is_lt(i, Nat.add(k, 1n+d)) == True{} : Bool}, +hx: {Th.Term.is_closed(x, d) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Term.lift(Con{x, Nil{}}, k, i), Nat.add(k, d)) == True{} : Bool}:
  match w:
    case MS.Tri.lt{+h}:
      %Sb.lift_lt(Con{x, Nil{}}, k, i, h) : {Th.Term.is_closed(_, Nat.add(k, d)) == True{} : Bool}
      Equal.sym(Bool, True{}, Nat.is_lt(i, Nat.add(k, d)), Sb.lt_add(i, k, d, h))
    case MS.Tri.eq{e}:
      %e : {Th.Term.is_closed(Ev.Term.lift(Con{x, Nil{}}, k, _), Nat.add(k, d)) == True{} : Bool}
      %MS.lift_self(x, Nil{}, k) : {Th.Term.is_closed(_, Nat.add(k, d)) == True{} : Bool}
      %K.add.comm(d, k) : {Th.Term.is_closed(Ev.Term.shift(x, k, 0n), _) == True{} : Bool}
      shift_closed(x, k, 0n, d, hx)
    case MS.Tri.gt{+j, +e, h}:
      %e : {Th.Term.is_closed(Ev.Term.lift(Con{x, Nil{}}, k, _), Nat.add(k, d)) == True{} : Bool}
      %Sb.lift_gt(x, k, j, h) : {Th.Term.is_closed(_, Nat.add(k, d)) == True{} : Bool}
      (%K.add.succ(k, d) : {Nat.is_lt(1n+j, _) == True{} : Bool}; (%Equal.sym(Nat, 1n+j, i, e) : {Nat.is_lt(_, Nat.add(k, 1n+d)) == True{} : Bool}; ht))

def subst1_closed(t: Bk.Term, +x: Bk.Term, +k: Nat, +d: Nat, +ht: {Th.Term.is_closed(t, Nat.add(k, 1n+d)) == True{} : Bool}, +hx: {Th.Term.is_closed(x, d) == True{} : Bool}) -> {Th.Term.is_closed(Ev.Term.subst(t, Con{x, Nil{}}, k), Nat.add(k, d)) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+i}:
      subst1_closed.var(i, x, k, d, MS.Tri.of(i, k), ht, hx)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +T}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(a, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(T, Con{x, Nil{}}, k), Nat.add(k, d)),
        subst1_closed(a, x, k, d, K.and.l(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(T, Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(T, x, k, d, K.and.r(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(T, Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Let{_, +v, +f}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(v, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(f, Con{x, Nil{}}, 1n+k), 1n+Nat.add(k, d)),
        subst1_closed(v, x, k, d, K.and.l(Th.Term.is_closed(v, Nat.add(k, 1n+d)), Th.Term.is_closed(f, 1n+Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(f, x, 1n+k, d, K.and.r(Th.Term.is_closed(v, Nat.add(k, 1n+d)), Th.Term.is_closed(f, 1n+Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Typ{+q}:
      subst1_closed(q, x, k, d, ht, hx)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(a, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(b, Con{x, Nil{}}, k), Nat.add(k, d)),
        subst1_closed(a, x, k, d, K.and.l(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(b, x, k, d, K.and.r(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.All{_, +A, +B}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(A, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(B, Con{x, Nil{}}, 1n+k), 1n+Nat.add(k, d)),
        subst1_closed(A, x, k, d, K.and.l(Th.Term.is_closed(A, Nat.add(k, 1n+d)), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(B, x, 1n+k, d, K.and.r(Th.Term.is_closed(A, Nat.add(k, 1n+d)), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Lam{_, +f}:
      subst1_closed(f, x, 1n+k, d, ht, hx)
    case Bk.Term.App{_, +f, +a}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(f, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(a, Con{x, Nil{}}, k), Nat.add(k, d)),
        subst1_closed(f, x, k, d, K.and.l(Th.Term.is_closed(f, Nat.add(k, 1n+d)), Th.Term.is_closed(a, Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(a, x, k, d, K.and.r(Th.Term.is_closed(f, Nat.add(k, 1n+d)), Th.Term.is_closed(a, Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Sig{_, +A, +B}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(A, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(B, Con{x, Nil{}}, 1n+k), 1n+Nat.add(k, d)),
        subst1_closed(A, x, k, d, K.and.l(Th.Term.is_closed(A, Nat.add(k, 1n+d)), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(B, x, 1n+k, d, K.and.r(Th.Term.is_closed(A, Nat.add(k, 1n+d)), Th.Term.is_closed(B, 1n+Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Tup{_, +a, +b}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(a, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(b, Con{x, Nil{}}, k), Nat.add(k, d)),
        subst1_closed(a, x, k, d, K.and.l(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(b, x, k, d, K.and.r(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Prj{+h}:
      subst1_closed(h, x, k, d, ht, hx)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +h, +m}:
      K.and.i(Th.Term.is_closed(Ev.Term.subst(h, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(m, Con{x, Nil{}}, k), Nat.add(k, d)),
        subst1_closed(h, x, k, d, K.and.l(Th.Term.is_closed(h, Nat.add(k, 1n+d)), Th.Term.is_closed(m, Nat.add(k, 1n+d)), ht), hx),
        subst1_closed(m, x, k, d, K.and.r(Th.Term.is_closed(h, Nat.add(k, 1n+d)), Th.Term.is_closed(m, Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +hbT = K.and.l(Bool.and(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d))), Th.Term.is_closed(T, Nat.add(k, 1n+d)), ht)
      K.and.i(Bool.and(Th.Term.is_closed(Ev.Term.subst(a, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(b, Con{x, Nil{}}, k), Nat.add(k, d))), Th.Term.is_closed(Ev.Term.subst(T, Con{x, Nil{}}, k), Nat.add(k, d)),
        K.and.i(Th.Term.is_closed(Ev.Term.subst(a, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(b, Con{x, Nil{}}, k), Nat.add(k, d)),
          subst1_closed(a, x, k, d, K.and.l(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d)), hbT), hx),
          subst1_closed(b, x, k, d, K.and.r(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d)), hbT), hx)),
        subst1_closed(T, x, k, d, K.and.r(Bool.and(Th.Term.is_closed(a, Nat.add(k, 1n+d)), Th.Term.is_closed(b, Nat.add(k, 1n+d))), Th.Term.is_closed(T, Nat.add(k, 1n+d)), ht), hx))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +heP = K.and.l(Bool.and(Th.Term.is_closed(e, Nat.add(k, 1n+d)), Th.Term.is_closed(P, 2n+Nat.add(k, 1n+d))), Th.Term.is_closed(f, Nat.add(k, 1n+d)), ht)
      K.and.i(Bool.and(Th.Term.is_closed(Ev.Term.subst(e, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(P, Con{x, Nil{}}, 2n+k), 2n+Nat.add(k, d))), Th.Term.is_closed(Ev.Term.subst(f, Con{x, Nil{}}, k), Nat.add(k, d)),
        K.and.i(Th.Term.is_closed(Ev.Term.subst(e, Con{x, Nil{}}, k), Nat.add(k, d)), Th.Term.is_closed(Ev.Term.subst(P, Con{x, Nil{}}, 2n+k), 2n+Nat.add(k, d)),
          subst1_closed(e, x, k, d, K.and.l(Th.Term.is_closed(e, Nat.add(k, 1n+d)), Th.Term.is_closed(P, 2n+Nat.add(k, 1n+d)), heP), hx),
          subst1_closed(P, x, 2n+k, d, K.and.r(Th.Term.is_closed(e, Nat.add(k, 1n+d)), Th.Term.is_closed(P, 2n+Nat.add(k, 1n+d)), heP), hx)),
        subst1_closed(f, x, k, d, K.and.r(Bool.and(Th.Term.is_closed(e, Nat.add(k, 1n+d)), Th.Term.is_closed(P, 2n+Nat.add(k, 1n+d))), Th.Term.is_closed(f, Nat.add(k, 1n+d)), ht), hx))

def qmin_closed.pick(a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, +a: Bk.Term, +b: Bk.Term, +d: Nat, ha: {Th.Term.is_closed(a, d) == True{} : Bool}, hb: {Th.Term.is_closed(b, d) == True{} : Bool}) -> {Th.Term.is_closed(Th.Term.qmin.pick(a2, b2, a0, b0, both1, a, b), d) == True{} : Bool}:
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

def closed_eq(-t: Bk.Term, -u: Bk.Term, -d: Nat, e: {t == u : Bk.Term}, h: {Th.Term.is_closed(t, d) == True{} : Bool}) -> {Th.Term.is_closed(u, d) == True{} : Bool}:
  %e : {Th.Term.is_closed(_, d) == True{} : Bool}
  h

def get_val(m: Maybe<Bk.Def>) -> Bk.Term:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      v
    case None{}:
      Bk.Term.Efq{}

def par_closed(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>, +d: Nat, +ht: {Th.Term.is_closed(t, d) == True{} : Bool}) -> {Th.Term.is_closed(u, d) == True{} : Bool}:
  match p:
    case Th.Par.var{+i, et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      closed_eq(t, Bk.Term.Var{i}, d, et, ht)
    case Th.Par.ref{+k, et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case Th.Par.ann{+x, +x2, +T, +T2, px, pT, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Ann{x, T}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(x2, d), Th.Term.is_closed(T2, d), par_closed(ds, x, x2, px, d, K.and.l(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), h0)), par_closed(ds, T, T2, pT, d, K.and.r(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), h0)))
    case Th.Par.lett{q, +v, +v2, +f, +f2, pv, pf, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Let{q, v, f}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(v2, d), Th.Term.is_closed(f2, 1n+d), par_closed(ds, v, v2, pv, d, K.and.l(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)), par_closed(ds, f, f2, pf, 1n+d, K.and.r(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)))
    case Th.Par.typ{+q, +q2, pq, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Typ{q}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      par_closed(ds, q, q2, pq, d, h0)
    case Th.Par.min{+a, +a2, +b, +b2, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Min{a, b}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)), par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)))
    case Th.Par.all{q, +A, +A2, +B, +B2, pA, pB, et, eu}:
      +h0 = closed_eq(t, Bk.Term.All{q, A, B}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), par_closed(ds, A, A2, pA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)), par_closed(ds, B, B2, pB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)))
    case Th.Par.lam{q, p0, +f, +f2, pf, _, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Lam{q, f}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Lam{p0, f2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      par_closed(ds, f, f2, pf, 1n+d, h0)
    case Th.Par.app{q, +f, +f2, +x, +x2, pf, px, et, eu}:
      +h0 = closed_eq(t, Bk.Term.App{q, f, x}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(f2, d), Th.Term.is_closed(x2, d), par_closed(ds, f, f2, pf, d, K.and.l(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), h0)), par_closed(ds, x, x2, px, d, K.and.r(Th.Term.is_closed(f, d), Th.Term.is_closed(x, d), h0)))
    case Th.Par.sig{q, +A, +A2, +B, +B2, pA, pB, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Sig{q, A, B}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(A2, d), Th.Term.is_closed(B2, 1n+d), par_closed(ds, A, A2, pA, d, K.and.l(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)), par_closed(ds, B, B2, pB, 1n+d, K.and.r(Th.Term.is_closed(A, d), Th.Term.is_closed(B, 1n+d), h0)))
    case Th.Par.tup{q, +a, +a2, +b, +b2, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Tup{q, a, b}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)), par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)))
    case Th.Par.prj{+h, +h2, ph, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Prj{h}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      par_closed(ds, h, h2, ph, d, h0)
    case Th.Par.enu{ks, et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case Th.Par.lab{k, et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case Th.Par.mat{k, +h, +h2, +m, +m2, ph, pm, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Mat{k, h, m}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(h2, d), Th.Term.is_closed(m2, d), par_closed(ds, h, h2, ph, d, K.and.l(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), h0)), par_closed(ds, m, m2, pm, d, K.and.r(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), h0)))
    case Th.Par.efq{et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case Th.Par.eql{+a, +a2, +b, +b2, +T, +T2, pa, pb, pT, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Eql{a, b, T}, d, et, ht)
      +hab = K.and.l(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), h0)
      %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Bool.and(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d)), Th.Term.is_closed(T2, d),
        K.and.i(Th.Term.is_closed(a2, d), Th.Term.is_closed(b2, d), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab)), par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab))),
        par_closed(ds, T, T2, pT, d, K.and.r(Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), Th.Term.is_closed(T, d), h0)))
    case Th.Par.rfl{et, eu}:
      %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      {==}
    case Th.Par.rwt{+e, +e2, +P, +P2, +f, +f2, pe, pP, pf, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Rwt{e, P, f}, d, et, ht)
      +heP = K.and.l(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), h0)
      %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Bool.and(Th.Term.is_closed(e2, d), Th.Term.is_closed(P2, 2n+d)), Th.Term.is_closed(f2, d),
        K.and.i(Th.Term.is_closed(e2, d), Th.Term.is_closed(P2, 2n+d), par_closed(ds, e, e2, pe, d, K.and.l(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d), heP)), par_closed(ds, P, P2, pP, 2n+d, K.and.r(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d), heP))),
        par_closed(ds, f, f2, pf, d, K.and.r(Bool.and(Th.Term.is_closed(e, d), Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), h0)))
    case Th.Par.delta{+k, +nm, +T, +o, +eg, +ec, _}:
      +ev = Equal.cong(Maybe<Bk.Def>, Bk.Term, x => get_val(x), Ev.Book.get(ds, k), Some{Bk.Def{nm, T, u, o}}, eg)
      %ev : {Th.Term.is_closed(_, d) == True{} : Bool}
      Fr.closed_more(get_val(Ev.Book.get(ds, k)), d, (%Equal.sym(Bk.Term, get_val(Ev.Book.get(ds, k)), u, ev) : {Th.Term.is_closed(_, 0n) == True{} : Bool}; ec))
    case Th.Par.unann{+x, +T, px, et}:
      +h0 = closed_eq(t, Bk.Term.Ann{x, T}, d, et, ht)
      par_closed(ds, x, u, px, d, K.and.l(Th.Term.is_closed(x, d), Th.Term.is_closed(T, d), h0))
    case Th.Par.unlet{q, +v, +v2, +f, +f2, pv, pf, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Let{q, v, f}, d, et, ht)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      subst1_closed(f2, v2, 0n, d, par_closed(ds, f, f2, pf, 1n+d, K.and.r(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)), par_closed(ds, v, v2, pv, d, K.and.l(Th.Term.is_closed(v, d), Th.Term.is_closed(f, 1n+d), h0)))
    case Th.Par.beta{q, p0, +f, +f2, +x, +x2, pf, px, et, eu}:
      +h0 = closed_eq(t, Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, d, et, ht)
      %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      subst1_closed(f2, x2, 0n, d, par_closed(ds, f, f2, pf, 1n+d, K.and.l(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, d), h0)), par_closed(ds, x, x2, px, d, K.and.r(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, d), h0)))
    case Th.Par.split{q, r, +h, +h2, +a, +a2, +b, +b2, ph, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, d, et, ht)
      +hab = K.and.r(Th.Term.is_closed(h, d), Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), h0)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Bool.and(Th.Term.is_closed(h2, d), Th.Term.is_closed(a2, d)), Th.Term.is_closed(b2, d),
        K.and.i(Th.Term.is_closed(h2, d), Th.Term.is_closed(a2, d), par_closed(ds, h, h2, ph, d, K.and.l(Th.Term.is_closed(h, d), Bool.and(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d)), h0)), par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab))),
        par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), hab)))
    case Th.Par.hit{q, k, +h, +m, ph, et}:
      +h0 = closed_eq(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, d, et, ht)
      par_closed(ds, h, u, ph, d, K.and.l(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), K.and.l(Bool.and(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d)), True{}, h0)))
    case Th.Par.miss{q, j, k, +h, +m, +m2, pm, _, et, eu}:
      +h0 = closed_eq(t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, d, et, ht)
      %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      K.and.i(Th.Term.is_closed(m2, d), True{}, par_closed(ds, m, m2, pm, d, K.and.r(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d), K.and.l(Bool.and(Th.Term.is_closed(h, d), Th.Term.is_closed(m, d)), True{}, h0))), {==})
    case Th.Par.cast{+P, +f, pf, et}:
      +h0 = closed_eq(t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, d, et, ht)
      par_closed(ds, f, u, pf, d, K.and.r(Bool.and(True{}, Th.Term.is_closed(P, 2n+d)), Th.Term.is_closed(f, d), h0))
    case Th.Par.meet{+a, +a2, +b, +b2, pa, pb, et, eu}:
      +h0 = closed_eq(t, Bk.Term.Min{a, b}, d, et, ht)
      %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : {Th.Term.is_closed(_, d) == True{} : Bool}
      qmin_closed.pick(Th.Term.is_quan(a2, Bk.Quan.Q2{}), Th.Term.is_quan(b2, Bk.Quan.Q2{}), Th.Term.is_quan(a2, Bk.Quan.Q0{}), Th.Term.is_quan(b2, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a2, Bk.Quan.Q1{}), Th.Term.is_quan(b2, Bk.Quan.Q1{})), a2, b2, d,
        par_closed(ds, a, a2, pa, d, K.and.l(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)),
        par_closed(ds, b, b2, pb, d, K.and.r(Th.Term.is_closed(a, d), Th.Term.is_closed(b, d), h0)))

def run_closed(+ds: List<&2, Bk.Def>, -t: Bk.Term, +u: Bk.Term, r: MF.Run<ds, t, u>, +d: Nat, +ht: {Th.Term.is_closed(t, d) == True{} : Bool}) -> {Th.Term.is_closed(u, d) == True{} : Bool}:
  match r:
    case MF.Run.refl{e}:
      %e : {Th.Term.is_closed(_, d) == True{} : Bool}
      ht
    case MF.Run.step{+m, s, rest}:
      run_closed(ds, m, u, rest, d, par_closed(ds, t, m, MP.Step.par(ds, t, m, s), d, ht))

def inst_var0_closed.var(+i: Nat, +d: Nat, w: MS.Tri<i, d>, +ht: {Nat.is_lt(i, 1n+d) == True{} : Bool}) -> {Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, i) == Bk.Term.Var{i} : Bk.Term}:
  match w:
    case MS.Tri.lt{h}:
      Equal.sym(Bk.Term, Bk.Term.Var{i}, Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, i), Sb.lift_lt(Con{Bk.Term.Var{0n}, Nil{}}, d, i, h))
    case MS.Tri.eq{e}:
      %e : {Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, _) == Bk.Term.Var{_} : Bk.Term}
      Equal.sym(Bk.Term, Bk.Term.Var{d}, Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, d), MS.lift_self(Bk.Term.Var{0n}, Nil{}, d))
    case MS.Tri.gt{+j, e, h}:
      K.ff({Ev.Term.lift(Con{Bk.Term.Var{0n}, Nil{}}, d, i) == Bk.Term.Var{i} : Bk.Term},
        Equal.trans(Bool, False{}, Nat.is_lt(j, d), True{}, h, (%Equal.sym(Nat, 1n+j, i, e) : {Nat.is_lt(_, 1n+d) == True{} : Bool}; ht)))

def inst_var0_closed(t: Bk.Term, +d: Nat, +ht: {Th.Term.is_closed(t, 1n+d) == True{} : Bool}) -> {Ev.Term.subst(t, Con{Bk.Term.Var{0n}, Nil{}}, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      inst_var0_closed.var(i, d, MS.Tri.of(i, d), ht)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +T}:
      MS.Cg.Ann(Ev.Term.subst(a, Con{Bk.Term.Var{0n}, Nil{}}, d), a, Ev.Term.subst(T, Con{Bk.Term.Var{0n}, Nil{}}, d), T,
        inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(T, 1n+d), ht)),
        inst_var0_closed(T, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(T, 1n+d), ht)))
    case Bk.Term.Let{+q, +v, +f}:
      MS.Cg.Let(q, Ev.Term.subst(v, Con{Bk.Term.Var{0n}, Nil{}}, d), v, Ev.Term.subst(f, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d), f,
        inst_var0_closed(v, d, K.and.l(Th.Term.is_closed(v, 1n+d), Th.Term.is_closed(f, 2n+d), ht)),
        inst_var0_closed(f, 1n+d, K.and.r(Th.Term.is_closed(v, 1n+d), Th.Term.is_closed(f, 2n+d), ht)))
    case Bk.Term.Typ{+q}:
      Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.Typ{x}, Ev.Term.subst(q, Con{Bk.Term.Var{0n}, Nil{}}, d), q, inst_var0_closed(q, d, ht))
    case Bk.Term.Min{+a, +b}:
      MS.Cg.Min(Ev.Term.subst(a, Con{Bk.Term.Var{0n}, Nil{}}, d), a, Ev.Term.subst(b, Con{Bk.Term.Var{0n}, Nil{}}, d), b,
        inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)),
        inst_var0_closed(b, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)))
    case Bk.Term.All{+q, +A, +B}:
      MS.Cg.All(q, Ev.Term.subst(A, Con{Bk.Term.Var{0n}, Nil{}}, d), A, Ev.Term.subst(B, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d), B,
        inst_var0_closed(A, d, K.and.l(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)),
        inst_var0_closed(B, 1n+d, K.and.r(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)))
    case Bk.Term.Lam{+q, +f}:
      Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.Lam{q, x}, Ev.Term.subst(f, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d), f, inst_var0_closed(f, 1n+d, ht))
    case Bk.Term.App{+q, +f, +x}:
      MS.Cg.App(q, Ev.Term.subst(f, Con{Bk.Term.Var{0n}, Nil{}}, d), f, Ev.Term.subst(x, Con{Bk.Term.Var{0n}, Nil{}}, d), x,
        inst_var0_closed(f, d, K.and.l(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, 1n+d), ht)),
        inst_var0_closed(x, d, K.and.r(Th.Term.is_closed(f, 1n+d), Th.Term.is_closed(x, 1n+d), ht)))
    case Bk.Term.Sig{+q, +A, +B}:
      MS.Cg.Sig(q, Ev.Term.subst(A, Con{Bk.Term.Var{0n}, Nil{}}, d), A, Ev.Term.subst(B, Con{Bk.Term.Var{0n}, Nil{}}, 1n+d), B,
        inst_var0_closed(A, d, K.and.l(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)),
        inst_var0_closed(B, 1n+d, K.and.r(Th.Term.is_closed(A, 1n+d), Th.Term.is_closed(B, 2n+d), ht)))
    case Bk.Term.Tup{+q, +a, +b}:
      MS.Cg.Tup(q, Ev.Term.subst(a, Con{Bk.Term.Var{0n}, Nil{}}, d), a, Ev.Term.subst(b, Con{Bk.Term.Var{0n}, Nil{}}, d), b,
        inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)),
        inst_var0_closed(b, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), ht)))
    case Bk.Term.Prj{+h}:
      Equal.cong(Bk.Term, Bk.Term, x => Bk.Term.Prj{x}, Ev.Term.subst(h, Con{Bk.Term.Var{0n}, Nil{}}, d), h, inst_var0_closed(h, d, ht))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      MS.Cg.Mat(k, Ev.Term.subst(h, Con{Bk.Term.Var{0n}, Nil{}}, d), h, Ev.Term.subst(m, Con{Bk.Term.Var{0n}, Nil{}}, d), m,
        inst_var0_closed(h, d, K.and.l(Th.Term.is_closed(h, 1n+d), Th.Term.is_closed(m, 1n+d), ht)),
        inst_var0_closed(m, d, K.and.r(Th.Term.is_closed(h, 1n+d), Th.Term.is_closed(m, 1n+d), ht)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      +hab = K.and.l(Bool.and(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d)), Th.Term.is_closed(T, 1n+d), ht)
      MS.Cg.Eql(Ev.Term.subst(a, Con{Bk.Term.Var{0n}, Nil{}}, d), a, Ev.Term.subst(b, Con{Bk.Term.Var{0n}, Nil{}}, d), b, Ev.Term.subst(T, Con{Bk.Term.Var{0n}, Nil{}}, d), T,
        inst_var0_closed(a, d, K.and.l(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), hab)),
        inst_var0_closed(b, d, K.and.r(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d), hab)),
        inst_var0_closed(T, d, K.and.r(Bool.and(Th.Term.is_closed(a, 1n+d), Th.Term.is_closed(b, 1n+d)), Th.Term.is_closed(T, 1n+d), ht)))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      +heP = K.and.l(Bool.and(Th.Term.is_closed(e, 1n+d), Th.Term.is_closed(P, 3n+d)), Th.Term.is_closed(f, 1n+d), ht)
      MS.Cg.Rwt(Ev.Term.subst(e, Con{Bk.Term.Var{0n}, Nil{}}, d), e, Ev.Term.subst(P, Con{Bk.Term.Var{0n}, Nil{}}, 2n+d), P, Ev.Term.subst(f, Con{Bk.Term.Var{0n}, Nil{}}, d), f,
        inst_var0_closed(e, d, K.and.l(Th.Term.is_closed(e, 1n+d), Th.Term.is_closed(P, 3n+d), heP)),
        inst_var0_closed(P, 2n+d, K.and.r(Th.Term.is_closed(e, 1n+d), Th.Term.is_closed(P, 3n+d), heP)),
        inst_var0_closed(f, d, K.and.r(Bool.and(Th.Term.is_closed(e, 1n+d), Th.Term.is_closed(P, 3n+d)), Th.Term.is_closed(f, 1n+d), ht)))

# Backward FitsD inversion on All, and Var inversion
# --------------------------------------------------

type FitAllBack<-ds: List<&2, Bk.Def>, -U: Bk.Term, -q: Bk.Quan, -C: Bk.Term, -D: Bk.Term> is Data:
  FitAllBack{A: Bk.Term, B: Bk.Term, c: TD.ConvD<ds, U, Bk.Term.All{q, A, B}>, pA: TD.FitsD<ds, C, A>, pB: TD.FitsD<ds, B, D>}

def fit_all_back.at(-ds: List<&2, Bk.Def>, -U: Bk.Term, +q0: Bk.Quan, +A0: Bk.Term, +B0: Bk.Term, +C0: Bk.Term, +D0: Bk.Term, +q: Bk.Quan, +C: Bk.Term, +D: Bk.Term, pA: TD.FitsD<ds, C0, A0>, pB: TD.FitsD<ds, B0, D0>, eU: {U == Bk.Term.All{q0, A0, B0} : Bk.Term}, s: RC.SameAll<ds, q0, C0, D0, q, C, D>) -> FitAllBack<ds, U, q, C, D>:
  match s:
    case RC.SameAll{eq, cC, cD}:
      FitAllBack{A0, B0, (%eq : TD.ConvD<ds, U, Bk.Term.All{_, A0, B0}>; RW.eq_conv(ds, U, Bk.Term.All{q0, A0, B0}, eU)),
        TD.FitsD.trans{C0, TD.FitsD.conv{TD.ConvD.sym(ds, C0, C, cC)}, pA},
        TD.FitsD.trans{D0, pB, TD.FitsD.conv{cD}}}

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
    case TD.FitsD.typ{+g, +h, _, _, eT}:
      RF.apart(FitAllBack<ds, U, q, C, D>, ds, Bk.Term.Typ{h}, Bk.Term.All{q, C, D}, 0n, 1n, RF.at_form(ds, T, Bk.Term.Typ{h}, Bk.Term.All{q, C, D}, T1, t1, eT, c), {==}, {==}, {==})
    case TD.FitsD.enu{+ks, +js, _, _, eT}:
      RF.apart(FitAllBack<ds, U, q, C, D>, ds, Bk.Term.Enu{js}, Bk.Term.All{q, C, D}, 3n, 1n, RF.at_form(ds, T, Bk.Term.Enu{js}, Bk.Term.All{q, C, D}, T1, t1, eT, c), {==}, {==}, {==})
    case TD.FitsD.all{+q0, +A0, +B0, +C0, +D0, pA, pB, eU, eT}:
      fit_all_back.at(ds, U, q0, A0, B0, C0, D0, q, C, D, pA, pB, eU, RC.same_all(ds, q0, C0, D0, q, C, D, RF.at_form(ds, T, Bk.Term.All{q0, C0, D0}, Bk.Term.All{q, C, D}, T1, t1, eT, c)))
    case TD.FitsD.trans{+M, p1, p2}:
      fit_all_back.trans(ds, U, M, q, C, D, fit_all_back(ds, M, T, p2, T1, t1, q, C, D, c), A => B => c0 => fit_all_back(ds, U, M, p1, M, {==}, q, A, B, c0))

def is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def var_idx(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{i}:
      i
    case _:
      0n

def var_at(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +i: Nat, +A: Bk.Term, et: {t == Bk.Term.Var{i} : Bk.Term}, eg: {Th.Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>}) -> TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>:
  match p:
    case TD.TypedD.var{+i0, +A0, eg0, et0, eT}:
      +ei = Equal.cong(Bk.Term, Nat, s => var_idx(s), Bk.Term.Var{i0}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Var{i0}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Var{i0}, et0), et))
      +eA = TS.some_inj(A0, A, Equal.trans(Maybe<Bk.Term>, Some{A0}, Th.Ctx.get(G, i), Some{A}, Equal.sym(Maybe<Bk.Term>, Th.Ctx.get(G, i), Some{A0}, (%ei : {Th.Ctx.get(G, _) == Some{A0} : Maybe<Bk.Term>}; eg0)), eg))
      %Equal.sym(Bk.Term, T, Ev.Term.shift(A0, 1n+i0, 0n), eT) : TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), _>
      %ei : TD.FitsD<ds, Ev.Term.shift(A, 1n+_, 0n), Ev.Term.shift(A0, 1n+i0, 0n)>
      %eA : TD.FitsD<ds, Ev.Term.shift(_, 1n+i0, 0n), Ev.Term.shift(A0, 1n+i0, 0n)>
      RC.fits_refl(ds, Ev.Term.shift(A0, 1n+i0, 0n))
    case TD.TypedD.conv{+U, q, f}:
      TD.FitsD.trans{U, var_at(ds, G, t, U, q, i, A, et, eg), f}
    case TD.TypedD.ref{+k, _, _, _, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Ref{k}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Ref{k}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et0), et)))
    case TD.TypedD.ann{+x, _, _, et0}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Ann{x, T}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Ann{x, T}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et0), et)))
    case TD.TypedD.lett{+q, +v, _, +f, _, _, _, et0}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Let{q, v, f}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Let{q, v, f}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et0), et)))
    case TD.TypedD.typ{+q, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Typ{q}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Typ{q}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et0), et)))
    case TD.TypedD.min{+a, +b, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Min{a, b}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Min{a, b}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et0), et)))
    case TD.TypedD.all{+q, +A0, +B0, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.All{q, A0, B0}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.All{q, A0, B0}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.All{q, A0, B0}, et0), et)))
    case TD.TypedD.lam{+q, _, _, _, +f, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Lam{q, f}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Lam{q, f}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et0), et)))
    case TD.TypedD.app{+q, +f, +x, _, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.App{q, f, x}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.App{q, f, x}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et0), et)))
    case TD.TypedD.sig{+q, +A0, +B0, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Sig{q, A0, B0}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Sig{q, A0, B0}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A0, B0}, et0), et)))
    case TD.TypedD.tup{+q, +a, +b, _, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Tup{q, a, b}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Tup{q, a, b}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et0), et)))
    case TD.TypedD.prj{_, _, +h, _, _, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Prj{h}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Prj{h}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et0), et)))
    case TD.TypedD.enu{+ks, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Enu{ks}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Enu{ks}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Enu{ks}, et0), et)))
    case TD.TypedD.lab{+k, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Lab{k}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Lab{k}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et0), et)))
    case TD.TypedD.mat{_, +k, _, +h, +m, _, _, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Mat{k, h, m}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Mat{k, h, m}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et0), et)))
    case TD.TypedD.efq{_, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Efq{}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Efq{}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et0), et)))
    case TD.TypedD.eql{+a, +b, +A0, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Eql{a, b, A0}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Eql{a, b, A0}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, A0}, et0), et)))
    case TD.TypedD.rfl{_, _, _, _, et0, _}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Rfl{}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Rfl{}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et0), et)))
    case TD.TypedD.rwt{+e, +P, +f, _, _, _, _, _, _, _, et0}:
      K.ff(TD.FitsD<ds, Ev.Term.shift(A, 1n+i, 0n), T>, Equal.cong(Bk.Term, Bool, s => is_var(s), Bk.Term.Rwt{e, P, f}, Bk.Term.Var{i}, Equal.trans(Bk.Term, Bk.Term.Rwt{e, P, f}, t, Bk.Term.Var{i}, Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et0), et)))

# Continuation typing from %do (F.Def.turn)
# -----------------------------------------

def unit_in_ctx(+ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, +E: Bk.Term, +f: Bk.Term, +g: Bk.Term, x: SM.Enum<ds, E, Pg.Program.name.unit()>) -> TD.TypedD<ds, G, Bk.Term.Lab{Pg.Program.name.unit()}, Ev.Term.inst(Ev.Term.subst(E, Con{f, Nil{}}, 1n), g)>:
  match x:
    case SM.Enum{+ks, c, h}:
      TD.TypedD.conv{Bk.Term.Enu{ks}, TD.TypedD.lab{Pg.Program.name.unit(), ks, h, {==}, {==}},
        TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(Ev.Term.subst(E, Con{f, Nil{}}, 1n), g), Bk.Term.Enu{ks},
          TD.ConvD.subst(ds, Ev.Term.subst(E, Con{f, Nil{}}, 1n), Bk.Term.Enu{ks}, TD.ConvD.subst(ds, E, Bk.Term.Enu{ks}, c, Con{f, Nil{}}, 1n), Con{g, Nil{}}, 0n))}}

def two_typed_ctx(+ds: List<&2, Bk.Def>, +S: Bk.Term, +F: Bk.Term, +G: Bk.Term, x: SM.Pair2<ds, S, F.Name.do(), F, G>) ->
  TD.TypedD<ds, Con{G, Con{F, Nil{}}}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{F.Name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}}}, S>:
  match x:
    case SM.Pair2{+A, +B, +C0, +E, eS, a, cB, cC, +kF, +kG, e}:
      +Gm = {Con{G, Con{F, Nil{}}} : List<&2, Bk.Term>}
      +pf = {(%Equal.sym(Bk.Term, F, Ev.Term.shift(F, 2n, 0n), MS.closed_up(F, 2n, 0n, kF)) : TD.TypedD<ds, Gm, Bk.Term.Var{1n}, _>; TD.TypedD.var{1n, F, {==}, {==}, {==}}) : TD.TypedD<ds, Gm, Bk.Term.Var{1n}, F>}
      +pg = {(%Equal.sym(Bk.Term, G, Ev.Term.shift(G, 1n, 0n), MS.closed_up(G, 1n, 0n, kG)) : TD.TypedD<ds, Gm, Bk.Term.Var{0n}, _>; TD.TypedD.var{0n, G, {==}, {==}, {==}}) : TD.TypedD<ds, Gm, Bk.Term.Var{0n}, G>}
      TD.TypedD.tup{Bk.Quan.Q1{}, Bk.Term.Lab{F.Name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}}, A, B,
        TO.typed_closed(ds, Gm, Bk.Term.Lab{F.Name.do()}, A, SM.lab_typed(ds, A, F.Name.do(), a)),
        TD.TypedD.conv{Bk.Term.Sig{Bk.Quan.Q1{}, F, C0},
          TD.TypedD.tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}, F, C0, pf,
            TD.TypedD.conv{Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, Bk.Term.Var{1n}),
              TD.TypedD.tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}, Ev.Term.inst(G, Bk.Term.Var{1n}), Ev.Term.subst(E, Con{Bk.Term.Var{1n}, Nil{}}, 1n),
                (%MS.closed_any(G, Con{Bk.Term.Var{1n}, Nil{}}, 0n, kG) : TD.TypedD<ds, Gm, Bk.Term.Var{0n}, _>; pg),
                unit_in_ctx(ds, Gm, E, Bk.Term.Var{1n}, Bk.Term.Var{0n}, e), {==}, {==}},
              TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(C0, Bk.Term.Var{1n}), Ev.Term.inst(Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, Bk.Term.Var{1n}), TD.ConvD.subst(ds, C0, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{Bk.Term.Var{1n}, Nil{}}, 0n))}},
            {==}, {==}},
          TD.FitsD.conv{TD.ConvD.sym(ds, Ev.Term.inst(B, Bk.Term.Lab{F.Name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C0}, cB)}},
        {==}, eS}

def both.pv(-ds: List<&2, Bk.Def>, -T: Bk.Term, -v: Bk.Term, b: RT.Both<ds, T, v>) -> TD.TypedD<ds, Nil{}, v, T>:
  match b:
    case RT.Both{_, pv}:
      pv

def turn_lam(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +C: Bk.Term, +S: Bk.Term, +F: Bk.Term, +G: Bk.Term,
  ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool},
  cC: TD.ConvD<es, C, S>, p2: SM.Pair2<es, S, F.Name.do(), F, G>) ->
  TD.TypedD<es, Con{G, Con{F, Nil{}}}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  +Gm = {Con{G, Con{F, Nil{}}} : List<&2, Bk.Term>}
  +T = {Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C} : Bk.Term}
  +u = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{F.Name.do()}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
  +r1 = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}}} : Bk.Term}
  +r2 = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +lm = {Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}} : Bk.Term}
  +mt = {Bk.Term.Mat{Pg.Program.name.unit(), lm, Bk.Term.Efq{}} : Bk.Term}
  +h2 = {Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, mt}} : Bk.Term}
  +h1 = {Bk.Term.Prj{Bk.Term.Lam{Bk.Quan.Q1{}, h2}} : Bk.Term}
  +ms = {F.Term.lam(F.Term.lam(F.Term.lam(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{2n}, Bk.Term.Var{1n}}))) : Bk.Term}
  +hd = {Bk.Term.Mat{F.Name.do(), h1, ms} : Bk.Term}
  +pt = TO.typed_closed(es, Gm, Bk.Term.Prj{hd}, Bk.Term.All{Bk.Quan.Q1{}, C, T}, both.pv(es, Bk.Term.All{Bk.Quan.Q1{}, C, T}, Bk.Term.Prj{hd}, RT.looked(es, es, book, F.Name.own(F.Name.do()), F.Def.turn(C), ht)))
  +pu = {TD.TypedD.conv{S, two_typed_ctx(es, S, F, G, p2), TD.FitsD.conv{TD.ConvD.sym(es, C, S, cC)}} : TD.TypedD<es, Gm, u, C>}
  +p0 = {(%Equal.sym(Bk.Term, T, Ev.Term.inst(T, u), MS.closed_any(T, Con{u, Nil{}}, 0n, K.and.i(True{}, Th.Term.is_closed(C, 1n), {==}, Fr.closed_more(C, 1n, hc)))) : TD.TypedD<es, Gm, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Prj{hd}, u}, _>; TD.TypedD.app{Bk.Quan.Q1{}, Bk.Term.Prj{hd}, u, C, T, pt, pu, {==}, {==}}) : TD.TypedD<es, Gm, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Prj{hd}, u}, T>}
  +p1 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Prj{hd}, u}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, hd, Bk.Term.Lab{F.Name.do()}}, r1}, T, p0,
    Th.Par.split{Bk.Quan.Q1{}, Bk.Quan.Q1{}, hd, hd, Bk.Term.Lab{F.Name.do()}, Bk.Term.Lab{F.Name.do()}, r1, r1, P.refl(es, hd), P.refl(es, Bk.Term.Lab{F.Name.do()}), P.refl(es, r1), {==}, {==}})
  +p2a = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, hd, Bk.Term.Lab{F.Name.do()}}, r1}, Bk.Term.App{Bk.Quan.Q1{}, h1, r1}, T, p1,
    Th.Par.app{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, hd, Bk.Term.Lab{F.Name.do()}}, h1, r1, r1, Th.Par.hit{Bk.Quan.Q1{}, F.Name.do(), h1, ms, P.refl(es, h1), {==}}, P.refl(es, r1), {==}, {==}})
  +p3 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, h1, r1}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, h2}, Bk.Term.Var{1n}}, r2}, T, p2a,
    Th.Par.split{Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, h2}, Bk.Term.Lam{Bk.Quan.Q1{}, h2}, Bk.Term.Var{1n}, Bk.Term.Var{1n}, r2, r2, P.refl(es, Bk.Term.Lam{Bk.Quan.Q1{}, h2}), P.refl(es, Bk.Term.Var{1n}), P.refl(es, r2), {==}, {==}})
  +p4 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, h2}, Bk.Term.Var{1n}}, r2}, Bk.Term.App{Bk.Quan.Q1{}, h2, r2}, T, p3,
    Th.Par.app{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, h2}, Bk.Term.Var{1n}}, h2, r2, r2, Th.Par.beta{Bk.Quan.Q1{}, Bk.Quan.Q1{}, h2, h2, Bk.Term.Var{1n}, Bk.Term.Var{1n}, P.refl(es, h2), P.refl(es, Bk.Term.Var{1n}), {==}, {==}}, P.refl(es, r2), {==}, {==}})
  +p5 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, h2, r2}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, mt}, Bk.Term.Var{0n}}, Bk.Term.Lab{Pg.Program.name.unit()}}, T, p4,
    Th.Par.split{Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, mt}, Bk.Term.Lam{Bk.Quan.Q1{}, mt}, Bk.Term.Var{0n}, Bk.Term.Var{0n}, Bk.Term.Lab{Pg.Program.name.unit()}, Bk.Term.Lab{Pg.Program.name.unit()}, P.refl(es, Bk.Term.Lam{Bk.Quan.Q1{}, mt}), P.refl(es, Bk.Term.Var{0n}), P.refl(es, Bk.Term.Lab{Pg.Program.name.unit()}), {==}, {==}})
  +p6 = RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, mt}, Bk.Term.Var{0n}}, Bk.Term.Lab{Pg.Program.name.unit()}}, Bk.Term.App{Bk.Quan.Q1{}, mt, Bk.Term.Lab{Pg.Program.name.unit()}}, T, p5,
    Th.Par.app{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Lam{Bk.Quan.Q1{}, mt}, Bk.Term.Var{0n}}, mt, Bk.Term.Lab{Pg.Program.name.unit()}, Bk.Term.Lab{Pg.Program.name.unit()}, Th.Par.beta{Bk.Quan.Q1{}, Bk.Quan.Q1{}, mt, mt, Bk.Term.Var{0n}, Bk.Term.Var{0n}, P.refl(es, mt), P.refl(es, Bk.Term.Var{0n}), {==}, {==}}, P.refl(es, Bk.Term.Lab{Pg.Program.name.unit()}), {==}, {==}})
  RT.keeps_type()(es, book, Gm, Bk.Term.App{Bk.Quan.Q1{}, mt, Bk.Term.Lab{Pg.Program.name.unit()}}, lm, T, p6,
    Th.Par.hit{Bk.Quan.Q1{}, Pg.Program.name.unit(), lm, Bk.Term.Efq{}, P.refl(es, lm), {==}})

def eta_fits.run(+es: List<&2, Bk.Def>, +G: Bk.Term, +C: Bk.Term, +A0: Bk.Term, +B0: Bk.Term, +A1: Bk.Term, +B1: Bk.Term, +A2: Bk.Term, +B2: Bk.Term, +m: Bk.Term,
  +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, fA0: TD.FitsD<es, F.Type.bytes(), A0>, fB0: TD.FitsD<es, B0, C>, fA1: TD.FitsD<es, Ev.Term.shift(A0, 1n, 0n), A1>, fB1: TD.FitsD<es, Ev.Term.inst(B1, Bk.Term.Var{0n}), B0>,
  fA2: TD.FitsD<es, A1, A2>, fB2: TD.FitsD<es, B2, B1>, +pa: MF.Run<es, G, m>, ra: RC.RunAll<es, Bk.Quan.Q1{}, A2, B2, m>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match ra:
    case RC.RunAll{+mA, +mB, rA, rB, +em}:
      +km = closed_eq(m, Bk.Term.All{Bk.Quan.Q1{}, mA, mB}, 0n, em, run_closed(es, G, m, pa, 0n, kG))
      +kmA = K.and.l(Th.Term.is_closed(mA, 0n), Th.Term.is_closed(mB, 1n), km)
      +kmB = K.and.r(Th.Term.is_closed(mA, 0n), Th.Term.is_closed(mB, 1n), km)
      +fA_up = {TD.FitsD.trans{A1, fA1, TD.FitsD.trans{A2, fA2, TD.FitsD.conv{TD.ConvD{mA, rA, MF.Run.refl{{==}}}}}} : TD.FitsD<es, Ev.Term.shift(A0, 1n, 0n), mA>}
      +fA_sub = TD.FitsD.subst(es, Th.Term.up(A0), mA, fA_up, Con{Bk.Term.Rfl{}, Nil{}}, 0n)
      +eA0 = Equal.trans(Bk.Term, Ev.Term.subst(Th.Term.up(A0), Con{Bk.Term.Rfl{}, Nil{}}, 0n), Ev.Term.subst(A0, Nil{}, 0n), A0, TB.subst_up(A0, Bk.Term.Rfl{}, Nil{}), Equal.sym(Bk.Term, A0, Ev.Term.subst(A0, Nil{}, 0n), Sb.subst_nil(A0, 0n)))
      +ffA = {TD.FitsD.trans{A0, fA0, (%eA0 : TD.FitsD<es, _, mA>; (%Equal.sym(Bk.Term, mA, Ev.Term.subst(mA, Con{Bk.Term.Rfl{}, Nil{}}, 0n), MS.closed_any(mA, Con{Bk.Term.Rfl{}, Nil{}}, 0n, kmA)) : TD.FitsD<es, Ev.Term.subst(Th.Term.up(A0), Con{Bk.Term.Rfl{}, Nil{}}, 0n), _>; fA_sub))} : TD.FitsD<es, F.Type.bytes(), mA>}
      +fB_up = {TD.FitsD.trans{B2, TD.FitsD.conv{TD.ConvD{mB, MF.Run.refl{{==}}, rB}}, fB2} : TD.FitsD<es, mB, B1>}
      +fB_sub = TD.FitsD.subst(es, mB, B1, fB_up, Con{Bk.Term.Var{0n}, Nil{}}, 0n)
      +ffB = {TD.FitsD.trans{Ev.Term.inst(B1, Bk.Term.Var{0n}), (%inst_var0_closed(mB, 0n, kmB) : TD.FitsD<es, _, Ev.Term.inst(B1, Bk.Term.Var{0n})>; fB_sub), TD.FitsD.trans{B0, fB1, fB0}} : TD.FitsD<es, mB, C>}
      TD.FitsD.trans{Bk.Term.All{Bk.Quan.Q1{}, mA, mB},
        TD.FitsD.conv{TD.ConvD{Bk.Term.All{Bk.Quan.Q1{}, mA, mB}, (%em : MF.Run<es, G, _>; pa), MF.Run.refl{{==}}}},
        TD.FitsD.all{Bk.Quan.Q1{}, mA, mB, F.Type.bytes(), C, ffA, ffB, {==}, {==}}}

def eta_fits.back(+es: List<&2, Bk.Def>, +G: Bk.Term, +C: Bk.Term, +A0: Bk.Term, +B0: Bk.Term, +A1: Bk.Term, +B1: Bk.Term,
  +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, fA0: TD.FitsD<es, F.Type.bytes(), A0>, fB0: TD.FitsD<es, B0, C>, fA1: TD.FitsD<es, Ev.Term.shift(A0, 1n, 0n), A1>, fB1: TD.FitsD<es, Ev.Term.inst(B1, Bk.Term.Var{0n}), B0>,
  x: FitAllBack<es, G, Bk.Quan.Q1{}, A1, B1>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case FitAllBack{+A2, +B2, TD.ConvD{+m, pa, pb}, fA2, fB2}:
      eta_fits.run(es, G, C, A0, B0, A1, B1, A2, B2, m, kG, fA0, fB0, fA1, fB1, fA2, fB2, pa, RC.run_all(es, Bk.Term.All{Bk.Quan.Q1{}, A2, B2}, m, pb, Bk.Quan.Q1{}, A2, B2, {==}))

def eta_fits.app(+es: List<&2, Bk.Def>, +F: Bk.Term, +G: Bk.Term, +C: Bk.Term, +A0: Bk.Term, +B0: Bk.Term,
  +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, fA0: TD.FitsD<es, F.Type.bytes(), A0>, fB0: TD.FitsD<es, B0, C>,
  x: RG.Typed<es, Con{A0, Con{G, Con{F, Nil{}}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, B0>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenApp{+A1, +B1, p1, p0, eU}:
          +Gm = {Con{A0, Con{G, Con{F, Nil{}}}} : List<&2, Bk.Term>}
          +fG = {(%Equal.sym(Bk.Term, G, Ev.Term.shift(G, 2n, 0n), MS.closed_up(G, 2n, 0n, kG)) : TD.FitsD<es, _, Bk.Term.All{Bk.Quan.Q1{}, A1, B1}>; var_at(es, Gm, Bk.Term.Var{1n}, Bk.Term.All{Bk.Quan.Q1{}, A1, B1}, p1, 1n, G, {==}, {==})) : TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, A1, B1}>}
          +fA1 = var_at(es, Gm, Bk.Term.Var{0n}, A1, p0, 0n, A0, {==}, {==})
          +fB1 = {(%eU : TD.FitsD<es, _, B0>; fit) : TD.FitsD<es, Ev.Term.inst(B1, Bk.Term.Var{0n}), B0>}
          eta_fits.back(es, G, C, A0, B0, A1, B1, kG, fA0, fB0, fA1, fB1, fit_all_back(es, G, Bk.Term.All{Bk.Quan.Q1{}, A1, B1}, fG, Bk.Term.All{Bk.Quan.Q1{}, A1, B1}, {==}, Bk.Quan.Q1{}, A1, B1, TD.ConvD.refl(es, Bk.Term.All{Bk.Quan.Q1{}, A1, B1})))

def eta_fits.lam(+es: List<&2, Bk.Def>, +F: Bk.Term, +G: Bk.Term, +C: Bk.Term, +A0: Bk.Term, +B0: Bk.Term, +p0: Bk.Quan,
  +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, pf: TD.TypedD<es, Con{A0, Con{G, Con{F, Nil{}}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, B0>,
  af: RF.AllFits<es, p0, A0, B0, Bk.Quan.Q1{}, F.Type.bytes(), C>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match af:
    case RF.AllFits{_, fA0, fB0}:
      eta_fits.app(es, F, G, C, A0, B0, kG, fA0, fB0, RG.gen(es, Con{A0, Con{G, Con{F, Nil{}}}}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}, B0, pf, B0, {==}))

def eta_fits(+es: List<&2, Bk.Def>, +F: Bk.Term, +G: Bk.Term, +C: Bk.Term, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool},
  x: RG.Typed<es, Con{G, Con{F, Nil{}}}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>) -> TD.FitsD<es, G, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenLam{+p0, +A0, +B0, _, _, pf, eU}:
          eta_fits.lam(es, F, G, C, A0, B0, p0, kG, pf, RF.fits_all(es, p0, A0, B0, Bk.Quan.Q1{}, F.Type.bytes(), C, (%eU : TD.FitsD<es, _, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>; fit)))

# what a request typed at C says
type AskQ1<-es: List<&2, Bk.Def>, -C: Bk.Term, -q1: Bk.Quan, -q2: Bk.Quan, -q3: Bk.Quan, -ru: Bk.Term, -cu: Bk.Term> is Type:
  AskQ1{
    e1: {q1 == Bk.Quan.Q1{} : Bk.Quan},
    e2: {q2 == Bk.Quan.Q1{} : Bk.Quan},
    e3: {q3 == Bk.Quan.Q1{} : Bk.Quan},
    hr: @+o: List<&2, Word(8n)> -> {Pg.Program.unbytes(B.Term.whole(By.nf(ru))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} -> {Pg.Program.unbytes(By.nf(ru)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
    tc: TD.TypedD<es, Nil{}, cu, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}>
  }

def ask.s3(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +S: Bk.Term, +F: Bk.Term, +G: Bk.Term, -E: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, +cC: TD.ConvD<es, C, S>, +hF: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, F)) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  e1: {q1 == Bk.Quan.Q1{} : Bk.Quan}, e2: {q2 == Bk.Quan.Q1{} : Bk.Quan}, +pru: TD.TypedD<es, Nil{}, ru, F>, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool},
  p2: SM.Pair2<es, S, F.Name.do(), F, G>, x3: At1<es, q3, cu, Bk.Term.Lab{un}, Ev.Term.inst(G, ru), Ev.Term.subst(E, Con{ru, Nil{}}, 1n)>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match x3:
    case At1{e3, pcu0, _}:
      +pcu = {(%Equal.sym(Bk.Term, G, Ev.Term.inst(G, ru), MS.closed_any(G, Con{ru, Nil{}}, 0n, kG)) : TD.TypedD<es, Nil{}, cu, _>; pcu0) : TD.TypedD<es, Nil{}, cu, G>}
      +plam = turn_lam(es, book, C, S, F, G, ht, hc, cC, p2)
      +fit = eta_fits(es, F, G, C, kG, RG.gen(es, Con{G, Con{F, Nil{}}}, Bk.Term.Lam{Bk.Quan.Q1{}, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Var{1n}, Bk.Term.Var{0n}}}, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}, plam, Bk.Term.All{Bk.Quan.Q1{}, F.Type.bytes(), C}, {==}))
      AskQ1{e1, e2, e3,
        +o => +h => (%bytes_fix(o, es, live, bk, sub, ru, Sw.Type.form(bk, F), RW.at_conv(es, ru, F, Sw.Type.form(bk, F), pru, SM.form(es, live, bk, sub, F)), hF, h) : {Pg.Program.unbytes(_) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}; h),
        TD.TypedD.conv{G, pcu, fit}}

def ask.s2(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +S: Bk.Term, +F: Bk.Term, +G: Bk.Term, +C0: Bk.Term, +E0: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, +cC: TD.ConvD<es, C, S>, +hF: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, F)) == True{} : Bool},
  cC0: TD.ConvD<es, C0, Bk.Term.Sig{Bk.Quan.Q1{}, G, E0}>, +kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, p2: SM.Pair2<es, S, F.Name.do(), F, G>,
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  e1: {q1 == Bk.Quan.Q1{} : Bk.Quan}, x2: At1<es, q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}, F, C0>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match x2:
    case At1{e2, pru, pr2}:
      ask.s3(es, book, live, bk, sub, C, S, F, G, E0, ht, hc, cC, hF, q1, q2, q3, ru, cu, un, e1, e2, pru, kG, p2,
        at1(es, q3, cu, Bk.Term.Lab{un}, Ev.Term.inst(C0, ru), Ev.Term.inst(G, ru), Ev.Term.subst(E0, Con{ru, Nil{}}, 1n), pr2, TD.ConvD.subst(es, C0, Bk.Term.Sig{Bk.Quan.Q1{}, G, E0}, cC0, Con{ru, Nil{}}, 0n)))

def ask.pair2(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +A: Bk.Term, +B: Bk.Term, +F: Bk.Term, +G: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, +cC: TD.ConvD<es, C, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, +hF: {Sw.Bytes.is_type(bk, Sw.Type.form(bk, F)) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>, +hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool},
  e1: {q1 == Bk.Quan.Q1{} : Bk.Quan}, pr1: TD.TypedD<es, Nil{}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, Ev.Term.inst(B, Bk.Term.Lab{j})>,
  +p2: SM.Pair2<es, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F.Name.do(), F, G>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match p2:
    case SM.Pair2{+A0, +B0, +C0, +E0, eS, _, cB0, cC0, _, +kG, _}:
      +eB = Equal.cong(Bk.Term, Bk.Term, s => RC.Sig.B(s), Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, Bk.Term.Sig{Bk.Quan.Q1{}, A0, B0}, eS)
      +cB = {(%Equal.sym(Bk.Term, B, B0, eB) : TD.ConvD<es, Ev.Term.inst(_, Bk.Term.Lab{F.Name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C0}>; cB0) : TD.ConvD<es, Ev.Term.inst(B, Bk.Term.Lab{F.Name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, F, C0}>}
      +pr1d = {(%Np.name.eq(j, F.Name.do(), hj) : TD.TypedD<es, Nil{}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, Ev.Term.inst(B, Bk.Term.Lab{_})>; pr1) : TD.TypedD<es, Nil{}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, Ev.Term.inst(B, Bk.Term.Lab{F.Name.do()})>}
      ask.s2(es, book, live, bk, sub, C, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F, G, C0, E0, ht, hc, cC, hF, cC0, kG, p2, q1, q2, q3, ru, cu, un, e1,
        at1(es, q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}, Ev.Term.inst(B, Bk.Term.Lab{F.Name.do()}), F, C0, pr1d, cB))

def ask.two(xm: Maybe<&2, Sw.Two>, +es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +A: Bk.Term, +B: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, +cC: TD.ConvD<es, C, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>,
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F.Name.do())) == xm : Maybe<&2, Sw.Two>}, htwo: {F.Ask.two(bk, xm) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>, +hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool},
  e1: {q1 == Bk.Quan.Q1{} : Bk.Quan}, pr1: TD.TypedD<es, Nil{}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, Ev.Term.inst(B, Bk.Term.Lab{j})>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match xm:
    case None{}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, htwo)
    case Some{Sw.Two{+F, +G}}:
      ask.pair2(es, book, live, bk, sub, C, A, B, F, G, ht, hc, cC, htwo, q1, q2, q3, j, ru, cu, un, hj, e1, pr1,
        SM.pair2(es, live, bk, sub, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F.Name.do(), F, G, ex))

def ask.s1(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +A: Bk.Term, +B: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, +cC: TD.ConvD<es, C, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, cA: TD.ConvD<es, A, Bk.Term.Enu{ks}>,
  +he: {Bool.or(Bool.not(Th.Names.has(ks, F.Name.do())), F.Ask.two(bk, Sw.Type.two(bk, Sw.Type.arm(bk, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F.Name.do())))) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>, +hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool},
  x1: At1<es, q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, A, B>) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match x1:
    case At1{e1, pj, pr1}:
      +has = {(%Np.name.eq(j, F.Name.do(), hj) : {Th.Names.has(ks, _) == True{} : Bool}; has_lab(es, j, A, ks, pj, cA)) : {Th.Names.has(ks, F.Name.do()) == True{} : Bool}}
      ask.two(Sw.Type.two(bk, Sw.Type.arm(bk, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F.Name.do())), es, book, live, bk, sub, C, A, B, ht, hc, cC, {==},
        (%has : {Bool.or(Bool.not(_), F.Ask.two(bk, Sw.Type.two(bk, Sw.Type.arm(bk, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, F.Name.do())))) == True{} : Bool}; he),
        q1, q2, q3, j, ru, cu, un, hj, e1, pr1)

def ask.enu(E: Bk.Term, +es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term, +A: Bk.Term, +B: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, +cC: TD.ConvD<es, C, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>, cA: TD.ConvD<es, A, E>,
  +he: {F.Ask.enu(bk, E, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}}, C>, +hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool}) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match E:
    case Bk.Term.Enu{+ks}:
      ask.s1(es, book, live, bk, sub, C, A, B, ks, ht, hc, cC, cA, he, q1, q2, q3, j, ru, cu, un, hj,
        at1(es, q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}, C, A, B, pu, cC))
    case Bk.Term.Var{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Ref{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Ann{_, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Let{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Typ{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Min{_, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.All{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Lam{_, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.App{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Sig{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Tup{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Prj{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Lab{_}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Mat{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Efq{}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Eql{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Rfl{}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, he)

def ask.sig(S: Bk.Term, +es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, es), +C: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool}, cC: TD.ConvD<es, C, S>,
  +hk: {F.Ask.is_type(bk, S) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}}, C>, +hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool}) -> AskQ1<es, C, q1, q2, q3, ru, cu>:
  match S:
    case Bk.Term.Sig{+q, +A, +B}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(AskQ1<es, C, q1, q2, q3, ru, cu>, hk)
        case Bk.Quan.Q1{}:
          ask.enu(Sw.Type.form(bk, A), es, book, live, bk, sub, C, A, B, ht, hc, cC, SM.form(es, live, bk, sub, A), hk, q1, q2, q3, j, ru, cu, un, pu, hj)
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
def ask.q1(+es: List<&2, Bk.Def>, +book: Cl.Defs.Typed(es, es), +live: {Cl.Book.is_live(es) == True{} : Bool}, +C: Bk.Term,
  +ht: {Ev.Book.get(es, F.Name.own(F.Name.do())) == Some{F.Def.turn(C)} : Maybe<Bk.Def>}, +hc: {Th.Term.is_closed(C, 0n) == True{} : Bool},
  +hk: {F.Ask.is_type(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), Sw.Type.form(Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}), C)) == True{} : Bool},
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +j: List<&2, Word(8n)>, +ru: Bk.Term, +cu: Bk.Term, +un: List<&2, Word(8n)>,
  +pu: TD.TypedD<es, Nil{}, Bk.Term.Tup{q1, Bk.Term.Lab{j}, Bk.Term.Tup{q2, ru, Bk.Term.Tup{q3, cu, Bk.Term.Lab{un}}}}, C>, +hj: {Sd.Name.is_eq(j, F.Name.do()) == True{} : Bool}) ->
  AskQ1<es, C, q1, q2, q3, ru, cu>:
  +bk = Sw.Book.reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{})
  +sub = SM.sub_reach(256n, Sw.Term.refs(C, Nil{}), es, Nil{}, Unit{})
  ask.sig(Sw.Type.form(bk, C), es, book, live, bk, sub, C, ht, hc, SM.form(es, live, bk, sub, C), hk, q1, q2, q3, j, ru, cu, un, pu, hj)
