# Build: the halts that the readers of bytes force to be pairs of Q1 (O3b)
# ========================================================================
#
# Program.unbytes and Program.unword read pairs of Q1 only. A term typed at a type that Sw.Bytes.is_type (or
# Sw.Word.is_type, Sw.Bit.is_type) passes is read at pairs whose types are Sig{Q1, ..}: two pairs that fit one type have one
# quantity (SameSig). So where unbytes reads the whole of its nf, it reads its nf, unchanged.

import Base
import ../../../Book/Same/proof.bend as Smp
import ../../../Book/Same/impl.bend as Smi
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/claims.bend as Cl
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/run_type_conv.bend as RC
import ../../../Theory/proofs/run_type_gen.bend as RG
import ../../../Theory/proofs/run_type.bend as RT
import ../../../Theory/proofs/run_rewrite.bend as RW
import ../../../Theory/proofs/swap_main.bend as SM
import ../../../Theory/proofs/swap_test.bend as ST
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/bytes.bend as By
import ../../Prims/proofs/kit.bend as Np
import ../../../Shared/proofs/kit.bend as K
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
        K.and.l(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Smi.Term.same(Sw.Type.form(bk, G), D), hc),
        (%Equal.sym(Bk.Term, Sw.Type.form(bk, G), D, Smp.term.eq(Sw.Type.form(bk, G), D, K.and.r(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F)), Smi.Term.same(Sw.Type.form(bk, G), D), hc))) : {Sw.Bytes.is_type(bk, _) == True{} : Bool}; hD),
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

