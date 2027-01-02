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
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/bytes.bend as By
import ../../Prims/proofs/kit.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ./whole_bytes.bend as B
import ../../../Shared/proofs/split.bend as Sz
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# Wholes of nf
# ------------

# the whole of nf t is nf t
def is.of2(-p: Nat) -> Bool:
  K.Maybe.is(Word(1n+p), None{})

def Fix(t: Bk.Term) -> Type:
  {B.Term.whole(By.nf(t)) == By.nf(t) : Bk.Term}

def is_lab(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def is_lab.whole(x: Bk.Term) -> Bool:
  is_lab(B.Term.whole(By.nf(x)))


def is_tup(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def is_tup.whole(x: Bk.Term) -> Bool:
  is_tup(B.Term.whole(By.nf(x)))


type TupOf<-x: Bk.Term, -q: Bk.Quan, -y: Bk.Term, -z: Bk.Term> is Data:
  TupOf{q0: Bk.Quan, a: Bk.Term, b: Bk.Term, ex: {x == Bk.Term.Tup{q0, a, b} : Bk.Term}, eq: {Cd.Quan.whole(q0) == q : Bk.Quan}, ea: {B.Term.whole(By.nf(a)) == y : Bk.Term}, eb: {B.Term.whole(By.nf(b)) == z : Bk.Term}}

# x, whose whole of nf is the label k, is that label
def lab_of(x: Bk.Term, -k: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(x)) == Bk.Term.Lab{k} : Bk.Term}) -> {x == Bk.Term.Lab{k} : Bk.Term}:
  match x:
    case Bk.Term.Var{+z0}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Ref{+z0}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Typ{+z0}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Min{+z0, +z1}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Prj{+z0}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Enu{+z0}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Lab{_}:
      e
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({x == Bk.Term.Lab{k} : Bk.Term}, (%e : {is_lab.whole(x) == is_lab(_) : Bool}; {==}))

# x, whose whole of nf is a pair, is a pair, of parts whose wholes of nf are those of the pair
def tup_of(x: Bk.Term, -q: Bk.Quan, -y: Bk.Term, -z: Bk.Term, +e: {B.Term.whole(By.nf(x)) == Bk.Term.Tup{q, y, z} : Bk.Term}) -> TupOf<x, q, y, z>:
  match x:
    case Bk.Term.Var{+z0}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Ref{+z0}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Typ{+z0}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Min{+z0, +z1}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Lam{+z0, +z1}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      TupOf{z0, z1, z2, {==}, (%e : {RW.Tup.q(B.Term.whole(By.nf(x))) == RW.Tup.q(_) : Bk.Quan}; {==}), (%e : {RW.Tup.a(B.Term.whole(By.nf(x))) == RW.Tup.a(_) : Bk.Term}; {==}), (%e : {RW.Tup.b(B.Term.whole(By.nf(x))) == RW.Tup.b(_) : Bk.Term}; {==})}
    case Bk.Term.Prj{+z0}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Enu{+z0}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Lab{+z0}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(TupOf<x, q, y, z>, (%e : {is_tup.whole(x) == is_tup(_) : Bool}; {==}))

# What the readers read
# ---------------------

type UB<-s: Bk.Term, -o: List<&2, Word(8n)>> is Data:
  UB.nil{k: List<&2, Word(8n)>, u: List<&2, Word(8n)>, e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}} : Bk.Term}}
  UB.con{k: List<&2, Word(8n)>, w: Bk.Term, rest: Bk.Term, u: List<&2, Word(8n)>, x: Word(8n), o1: List<&2, Word(8n)>,
    e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}} : Bk.Term},
    ek: K.Yes(Sd.Name.is_eq(k, Pg.Program.name.con())), eo: {o == Con{x, o1} : List<&2, Word(8n)>},
    hw: {Pg.Program.unword(8n, w) == Some{x} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}}

def ub.con(+k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +u: List<&2, Word(8n)>, -x: List<&2, Word(8n)>, ok: Bool, mw: Maybe<&2, Word(8n)>, mr: Maybe<&2, List<&2, Word(8n)>>,
  eok: {Bool.and(Te.is_eq.con(k), Te2.is_eq.unit(u)) == ok : Bool}, ew: {Pg.Program.unword(8n, w) == mw : Maybe<&2, Word(8n)>}, er: {Pg.Program.unbytes(rest) == mr : Maybe<&2, List<&2, Word(8n)>>},
  h: {Pg.Program.unbytes.con(ok, mw, mr) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> UB<Te2.Tup.Lab(k, w, rest, u), x>:
  match ok mw mr:
    case True{} Some{+y} Some{+r}:
      UB.con{k, w, rest, u, y, r, {==}, K.and.l(Te.is_eq.con(k), Te2.is_eq.unit(u), eok),
        Equal.sym(List<&2, Word(8n)>, Con{y, r}, x, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, m => Sz.maybe((List<&2, Word(8n)>), m, m2 => (List<&2, Word(8n)>), Nil{}, y2 => y2), Some{Con{y, r}}, Some{x}, h)), ew, er}
    case True{} Some{_} None{}:
      K.ff(UB<Te2.Tup.Lab(k, w, rest, u), x>, (%h : {K.Maybe.is(List<&2, Word(8n)>, mr) == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case True{} None{} _:
      K.ff(UB<Te2.Tup.Lab(k, w, rest, u), x>, (%h : {K.Maybe.is(List<&2, Word(8n)>, mw) == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case False{} _ _:
      K.ff(UB<Te2.Tup.Lab(k, w, rest, u), x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))

type UW0<-s: Bk.Term> is Data:
  UW0{k: List<&2, Word(8n)>, u: List<&2, Word(8n)>, e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}} : Bk.Term}}

type UWS<-p: Nat, -s: Bk.Term> is Data:
  UWS{k: List<&2, Word(8n)>, bt: List<&2, Word(8n)>, u1: List<&2, Word(8n)>, w: Bk.Term, u2: List<&2, Word(8n)>,
    e: {s == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}} : Bk.Term},
    ek: K.Yes(Sd.Name.is_eq(k, Pg.Program.name.wcon())), x1: Word(p), hw: {Pg.Program.unword(p, w) == Some{x1} : Maybe<&2, Word(p)>}}

def uws.con(+p: Nat, +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w: Bk.Term, +u2: List<&2, Word(8n)>, -x: Word(1n+p), ok: Bool, mb: Maybe<&2, Bool>, mw: Maybe<&2, Word(p)>,
  eok: {Bool.and(Bool.and(Te.is_eq.wcon(k), Te2.is_eq.unit(u1)), Te2.is_eq.unit(u2)) == ok : Bool}, eb: {Pg.Program.unbit(bt) == mb : Maybe<&2, Bool>}, ew: {Pg.Program.unword(p, w) == mw : Maybe<&2, Word(p)>},
  h: {Pg.Program.unword.con(p, ok, mb, mw) == Some{x} : Maybe<&2, Word(1n+p)>}) -> UWS<p, Te2.Tup.Q14(k, bt, u1, w, u2)>:
  match ok mb mw:
    case True{} Some{_} Some{+y}:
      UWS{k, bt, u1, w, u2, {==}, K.and.l(Te.is_eq.wcon(k), Te2.is_eq.unit(u1), K.and.l(Bool.and(Te.is_eq.wcon(k), Te2.is_eq.unit(u1)), Te2.is_eq.unit(u2), eok)), y, ew}
    case True{} Some{_} None{}:
      K.ff(UWS<p, Te2.Tup.Q14(k, bt, u1, w, u2)>, (%h : {K.Maybe.is(Word(1n+p), mw) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case True{} None{} _:
      K.ff(UWS<p, Te2.Tup.Q14(k, bt, u1, w, u2)>, (%h : {K.Maybe.is(Word(1n+p), mb) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case False{} _ _:
      K.ff(UWS<p, Te2.Tup.Q14(k, bt, u1, w, u2)>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))

def ub(s: Bk.Term, -x: List<&2, Word(8n)>, h: {Pg.Program.unbytes(s) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> UB<s, x>:
  match s:
    case Bk.Term.Var{_}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Ref{_}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Ann{_, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Let{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Typ{_}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Min{_, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.All{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Lam{_, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.App{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Sig{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{_}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Ref{_}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Ann{_, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Let{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Typ{_}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Min{_, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.All{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Lam{_, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.App{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Sig{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Tup{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Prj{_}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Enu{_}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{_}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Ref{_}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Ann{_, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Let{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Typ{_}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Min{_, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.All{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Lam{_, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.App{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Sig{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Tup{+q2, +w, +c}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                    case Bk.Quan.Q1{}:
                      match c:
                        case Bk.Term.Var{_}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Ref{_}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Ann{_, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Let{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Typ{_}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Min{_, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.All{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Lam{_, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.App{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Sig{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Tup{+q3, +rest, +d}:
                          match q3:
                            case Bk.Quan.Q0{}:
                              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                            case Bk.Quan.Q1{}:
                              match d:
                                case Bk.Term.Var{_}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Ref{_}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Ann{_, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Let{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Typ{_}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Min{_, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.All{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Lam{_, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.App{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Sig{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Tup{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Prj{_}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Enu{_}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Lab{+u}:
                                  ub.con(k, w, rest, u, x, Bool.and(Te.is_eq.con(k), Te2.is_eq.unit(u)), Pg.Program.unword(8n, w), Pg.Program.unbytes(rest), {==}, {==}, {==}, h)
                                case Bk.Term.Mat{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Efq{}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Eql{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Rfl{}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                                case Bk.Term.Rwt{_, _, _}:
                                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                            case Bk.Quan.Q2{}:
                              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Prj{_}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Enu{_}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Lab{_}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Mat{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Efq{}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Eql{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Rfl{}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                        case Bk.Term.Rwt{_, _, _}:
                          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                    case Bk.Quan.Q2{}:
                      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Prj{_}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Enu{_}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Lab{+u}:
                  UB.nil{k, u, {==}}
                case Bk.Term.Mat{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Efq{}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Eql{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Rfl{}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
                case Bk.Term.Rwt{_, _, _}:
                  K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Mat{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Efq{}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Eql{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Rfl{}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
            case Bk.Term.Rwt{_, _, _}:
              K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
        case Bk.Quan.Q2{}:
          K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Prj{_}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Enu{_}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Lab{_}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Mat{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Eql{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))
    case Bk.Term.Rwt{_, _, _}:
      K.ff(UB<s, x>, (%h : {K.is.of2() == K.Maybe.is(List<&2, Word(8n)>, _) : Bool}; {==}))

def uw0(s: Bk.Term, -x: Word(0n), h: {Pg.Program.unword(0n, s) == Some{x} : Maybe<&2, Word(0n)>}) -> UW0<s>:
  match s:
    case Bk.Term.Var{_}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Ref{_}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Ann{_, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Let{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Typ{_}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Min{_, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.All{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Lam{_, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.App{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Sig{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{_}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Ref{_}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Ann{_, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Let{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Typ{_}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Min{_, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.All{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Lam{_, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.App{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Sig{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Tup{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Prj{_}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Enu{_}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{_}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Ref{_}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Ann{_, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Let{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Typ{_}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Min{_, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.All{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Lam{_, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.App{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Sig{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Tup{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Prj{_}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Enu{_}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Lab{+u}:
                  UW0{k, u, {==}}
                case Bk.Term.Mat{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Efq{}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Eql{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Rfl{}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
                case Bk.Term.Rwt{_, _, _}:
                  K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Mat{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Efq{}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Eql{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Rfl{}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
            case Bk.Term.Rwt{_, _, _}:
              K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
        case Bk.Quan.Q2{}:
          K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Prj{_}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Enu{_}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Lab{_}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Mat{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Eql{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))
    case Bk.Term.Rwt{_, _, _}:
      K.ff(UW0<s>, (%h : {K.Maybe.is(Word(0n), None{}) == K.Maybe.is(Word(0n), _) : Bool}; {==}))

def uws(+p: Nat, s: Bk.Term, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, s) == Some{x} : Maybe<&2, Word(1n+p)>}) -> UWS<p, s>:
  match s:
    case Bk.Term.Var{_}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Ref{_}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Ann{_, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Let{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Typ{_}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Min{_, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.All{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Lam{_, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.App{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Sig{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Tup{+q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Var{_}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Ref{_}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Ann{_, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Let{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Typ{_}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Min{_, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.All{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Lam{_, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.App{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Sig{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Tup{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Prj{_}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Enu{_}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Lab{+k}:
              match b:
                case Bk.Term.Var{_}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Ref{_}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Ann{_, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Let{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Typ{_}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Min{_, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.All{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Lam{_, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.App{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Sig{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Tup{+q2, +f, +g}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                    case Bk.Quan.Q1{}:
                      match f:
                        case Bk.Term.Var{_}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Ref{_}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Ann{_, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Let{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Typ{_}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Min{_, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.All{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Lam{_, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.App{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Sig{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Tup{+q4, +e1, +e2}:
                          match q4:
                            case Bk.Quan.Q0{}:
                              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                            case Bk.Quan.Q1{}:
                              match e1:
                                case Bk.Term.Var{_}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Ref{_}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Ann{_, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Let{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Typ{_}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Min{_, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.All{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Lam{_, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.App{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Sig{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Tup{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Prj{_}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Enu{_}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Lab{+bt}:
                                  match e2:
                                    case Bk.Term.Var{_}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Ref{_}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Ann{_, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Let{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Typ{_}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Min{_, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.All{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Lam{_, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.App{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Sig{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Tup{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Prj{_}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Enu{_}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Lab{+u1}:
                                      match g:
                                        case Bk.Term.Var{_}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Ref{_}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Ann{_, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Let{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Typ{_}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Min{_, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.All{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Lam{_, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.App{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Sig{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Tup{+q5, +w, +f2}:
                                          match q5:
                                            case Bk.Quan.Q0{}:
                                              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                            case Bk.Quan.Q1{}:
                                              match f2:
                                                case Bk.Term.Var{_}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Ref{_}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Ann{_, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Let{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Typ{_}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Min{_, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.All{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Lam{_, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.App{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Sig{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Tup{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Prj{_}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Enu{_}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Lab{+u2}:
                                                  uws.con(p, k, bt, u1, w, u2, x, Bool.and(Bool.and(Te.is_eq.wcon(k), Te2.is_eq.unit(u1)), Te2.is_eq.unit(u2)), Pg.Program.unbit(bt), Pg.Program.unword(p, w), {==}, {==}, {==}, h)
                                                case Bk.Term.Mat{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Efq{}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Eql{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Rfl{}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                                case Bk.Term.Rwt{_, _, _}:
                                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                            case Bk.Quan.Q2{}:
                                              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Prj{_}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Enu{_}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Lab{_}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Mat{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Efq{}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Eql{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Rfl{}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                        case Bk.Term.Rwt{_, _, _}:
                                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Mat{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Efq{}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Eql{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Rfl{}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                    case Bk.Term.Rwt{_, _, _}:
                                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Mat{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Efq{}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Eql{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Rfl{}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                                case Bk.Term.Rwt{_, _, _}:
                                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                            case Bk.Quan.Q2{}:
                              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Prj{_}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Enu{_}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Lab{_}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Mat{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Efq{}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Eql{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Rfl{}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                        case Bk.Term.Rwt{_, _, _}:
                          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                    case Bk.Quan.Q2{}:
                      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Prj{_}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Enu{_}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Lab{_}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Mat{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Efq{}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Eql{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Rfl{}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
                case Bk.Term.Rwt{_, _, _}:
                  K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Mat{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Efq{}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Eql{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Rfl{}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
            case Bk.Term.Rwt{_, _, _}:
              K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
        case Bk.Quan.Q2{}:
          K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Prj{_}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Enu{_}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Lab{_}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Mat{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Efq{}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Eql{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Rfl{}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))
    case Bk.Term.Rwt{_, _, _}:
      K.ff(UWS<p, s>, (%h : {is.of2(p) == K.Maybe.is(Word(1n+p), _) : Bool}; {==}))

# Pairs at a pair type of Q1
# --------------------------

type At1<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -A: Bk.Term, -B: Bk.Term> is Data:
  At1{eq: {q == Bk.Quan.Q1{} : Bk.Quan}, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>}

def at1.of(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, c: TD.ConvD<ds, T, Te2.Sig.Q1(A, B)>, x: RW.TupAt<ds, q, a, b, T>) -> At1<ds, q, a, b, A, B>:
  match x:
    case RW.TupAt{+A1, +B1, pa, pb, c1}:
      {\{RC.SameSig: eq => cA => cB => At1{eq, RW.at_conv(ds, a, A1, A, pa, cA), RW.at_conv(ds, b, Ev.Term.inst(B1, a), Ev.Term.inst(B, a), pb, TD.ConvD.subst(ds, B1, B, cB, Con{a, Nil{}}, 0n))}; \{}} : @s2: RC.SameSig<ds, q, A1, B1, Bk.Quan.Q1{}, A, B> -> At1<ds, q, a, b, A, B>}(RC.same_sig(ds, q, A1, B1, Bk.Quan.Q1{}, A, B, RC.conv(ds, Bk.Term.Sig{q, A1, B1}, T, Te2.Sig.Q1(A, B), TD.ConvD.sym(ds, T, Bk.Term.Sig{q, A1, B1}, c1), c)))

# a pair typed at a type that converts with a pair type of Q1 is of Q1, with parts at its parts
def at1(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, pt: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>, c: TD.ConvD<ds, T, Te2.Sig.Q1(A, B)>) -> At1<ds, q, a, b, A, B>:
  at1.of(ds, q, a, b, T, A, B, c, RW.tup_at(ds, T, q, a, b, RG.gen(ds, Nil{}, Bk.Term.Tup{q, a, b}, T, pt, T, {==})))

def fix_tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, eq: {q == Bk.Quan.Q1{} : Bk.Quan}, ea: Fix(a), eb: Fix(b)) -> Fix(Bk.Term.Tup{q, a, b}):
  %Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, eq) : {B.Term.whole(By.nf(Bk.Term.Tup{_, a, b})) == By.nf(Bk.Term.Tup{_, a, b}) : Bk.Term}
  %Equal.sym(Bk.Term, B.Term.whole(By.nf(a)), By.nf(a), ea) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, B.Term.whole(By.nf(b))} == Bk.Term.Tup{Bk.Quan.Q1{}, By.nf(a), By.nf(b)} : Bk.Term}
  %Equal.sym(Bk.Term, B.Term.whole(By.nf(b)), By.nf(b), eb) : {Bk.Term.Tup{Bk.Quan.Q1{}, By.nf(a), _} == Bk.Term.Tup{Bk.Quan.Q1{}, By.nf(a), By.nf(b)} : Bk.Term}
  {==}

def fix_eq(-w: Bk.Term, +t: Bk.Term, ex: {w == t : Bk.Term}, f: Fix(t)) -> Fix(w):
  (%Equal.sym(Bk.Term, w, t, ex) : {B.Term.whole(By.nf(_)) == By.nf(_) : Bk.Term}; f)

def fix_lab_eq(+a: Bk.Term, +k: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(a)) == Bk.Term.Lab{k} : Bk.Term}) -> Fix(a):
  fix_eq(a, Bk.Term.Lab{k}, lab_of(a, k, e), {==})

# the type of the fields of a constructor is a pair type of Q1
type Top<-T: Bk.Term> is Data:
  Top{A: Bk.Term, B: Bk.Term, eT: {T == Bk.Term.Sig{Bk.Quan.Q1{}, A, B} : Bk.Term}}

def top.arm(-ds: List<&2, Bk.Def>, -T: Bk.Term, -k: List<&2, Word(8n)>, -X: Bk.Term, x: SM.Arm<ds, T, k, X>) -> Top<T>:
  match x:
    case SM.Arm{+A, +B, eT, _, _}:
      Top{A, B, eT}

def top.none(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, e: {Sw.Type.arm(bk, T, k) == m : Maybe<Bk.Term>}, h: K.Yes(Sw.Type.none(m))) -> Top<T>:
  match m:
    case None{}:
      K.ff(Top<T>, h)
    case Some{+X}:
      top.arm(ds, T, k, X, SM.arm(T, ds, live, bk, sub, k, X, e))

def top(+ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, h: K.Yes(Sw.Type.none(Sw.Type.arm(bk, T, k)))) -> Top<T>:
  top.none(Sw.Type.arm(bk, T, k), ds, live, bk, sub, T, k, {==}, h)

# a pair typed at T, a pair type of Q1, is of Q1
def q1_top(+ds: List<&2, Bk.Def>, +T: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, pt: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>, x: Top<T>) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match x:
    case Top{+A, +B, eT}:
      {\{At1: eq => _ => _ => eq; \{}} : @x2: At1<ds, q, a, b, A, B> -> {q == Bk.Quan.Q1{} : Bk.Quan}}(at1(ds, q, a, b, T, A, B, pt, RW.eq_conv(ds, T, Te2.Sig.Q1(A, B), eT)))

def pair_fix(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, +A: Bk.Term, +B: Bk.Term, pt: TD.TypedD<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>, c: TD.ConvD<ds, T, Te2.Sig.Q1(A, B)>, ka: @pa: TD.TypedD<ds, Nil{}, a, A> -> Fix(a), kb: @pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)> -> Fix(b)) -> Fix(Bk.Term.Tup{q, a, b}):
  {\{At1: eq => pa2 => pb2 => fix_tup(q, a, b, eq, ka(pa2), kb(pb2)); \{}} : @x2: At1<ds, q, a, b, A, B> -> Fix(Bk.Term.Tup{q, a, b})}(at1(ds, q, a, b, T, A, B, pt, c))

# the label a, read as the name k, which is the name j
def lab_is(+a: Bk.Term, +k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(a)) == Bk.Term.Lab{k} : Bk.Term}, ek: K.Yes(Sd.Name.is_eq(k, j))) -> {Bk.Term.Lab{j} == a : Bk.Term}:
  Equal.sym(Bk.Term, a, Bk.Term.Lab{j}, (%Np.name.eq(k, j, ek) : {a == Bk.Term.Lab{_} : Bk.Term}; lab_of(a, k, e)))

# the field of type G, closed, after a first field f
def at_closed(+ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +t: Bk.Term, +G: Bk.Term, +f: Bk.Term, kG: K.Yes(Th.Term.is_closed(G, 0n)), p: TD.TypedD<ds, Nil{}, t, Ev.Term.inst(G, f)>) -> TD.TypedD<ds, Nil{}, t, Sw.Type.form(bk, G)>:
  RW.at_conv(ds, t, G, Sw.Type.form(bk, G), (%Equal.sym(Bk.Term, G, Ev.Term.subst(G, Con{f, Nil{}}, 0n), MS.closed_any(G, Con{f, Nil{}}, 0n, kG)) : TD.TypedD<ds, Nil{}, t, _>; p), SM.form(ds, live, bk, sub, G))

def WordRec(p: Nat, ds: List<&2, Bk.Def>, bk: List<&2, Bk.Def>) -> Type:
  @+w0: Bk.Term -> @+T0: Bk.Term -> @pw0: TD.TypedD<ds, Nil{}, w0, T0> -> @hT0: K.Yes(Sw.Word.is_type(p, bk, T0)) -> @x1: Word(p) -> @h1: {Pg.Program.unword(p, B.Term.whole(By.nf(w0))) == Some{x1} : Maybe<&2, Word(p)>} -> Fix(w0)

def words.s1(+p: Nat, +ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +F: Bk.Term, +G: Bk.Term,
  hb: K.Yes(Sw.Bit.is_type(bk, Sw.Type.form(bk, F))), hr: K.Yes(Sw.Word.is_type(p, bk, Sw.Type.form(bk, G))),
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>, +ek: K.Yes(Te.is_eq.wcon(k)), +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>},
  z1: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Te2.Tup.Q1(bt, u1), Te2.Tup.Q12(w1, u2)}>, x: SM.Pair2<ds, T, Pg.Program.name.wcon(), F, G>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match z1 x:
    case TupOf{+q1, +a1, +r1, +ex1, _, +ea1, er1} SM.Pair2{+A, +B, +C, +E, eT, _, cB, cC, _, +kG, _}:
      +t1 = Sw.Type.form(bk, F)
      {\{TupOf: +q2 => +c1 => +c2 => +ex2 => _ => ec1 => ec2 => {\{TupOf: +q3 => +d1 => +d2 => +ex3 => _ => ed1 => ed2 => \{TupOf: +q4 => +w0 => +d3 => +ex4 => _ => ew0 => ed3 => fix_eq(w, Bk.Term.Tup{q1, a1, r1}, ex1, pair_fix(ds, q1, a1, r1, T, A, B, (%ex1 : TD.TypedD<ds, Nil{}, _, T>; pw), RW.eq_conv(ds, T, Te2.Sig.Q1(A, B), eT), pa => fix_lab_eq(a1, k, ea1), pr => fix_eq(r1, Bk.Term.Tup{q2, c1, c2}, ex2, pair_fix(ds, q2, c1, c2, Ev.Term.inst(B, a1), F, C, (%ex2 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(B, a1)>; pr), (%lab_is(a1, k, Pg.Program.name.wcon(), ea1, ek) : TD.ConvD<ds, Ev.Term.inst(B, _), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>; cB), pc1 => fix_eq(c1, Bk.Term.Tup{q3, d1, d2}, ex3, fix_tup(q3, d1, d2, q1_top(ds, t1, q3, d1, d2, RW.at_conv(ds, Bk.Term.Tup{q3, d1, d2}, F, t1, (%ex3 : TD.TypedD<ds, Nil{}, _, F>; pc1), SM.form(ds, live, bk, sub, F)), top(ds, live, bk, sub, t1, Pg.Program.name.true(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, t1, Pg.Program.name.true())), Sw.Type.none(Sw.Type.arm(bk, t1, Pg.Program.name.false())), hb))), fix_lab_eq(d1, bt, ed1), fix_lab_eq(d2, u1, ed2))), pc2 => fix_eq(c2, Bk.Term.Tup{q4, w0, d3}, ex4, pair_fix(ds, q4, w0, d3, Ev.Term.inst(C, c1), Ev.Term.inst(G, c1), Ev.Term.subst(E, Con{c1, Nil{}}, 1n), (%ex4 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(C, c1)>; pc2), TD.ConvD.subst(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{c1, Nil{}}, 0n), pw0 => rec(w0, Sw.Type.form(bk, G), at_closed(ds, live, bk, sub, w0, G, c1, kG, pw0), hr, x1, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(w0)), w1, ew0) : {Pg.Program.unword(p, _) == Some{x1} : Maybe<&2, Word(p)>}; hw)), pd => fix_lab_eq(d3, u2, ed3))))))); \{}}; \{}} : @z32: TupOf<c1, Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}> -> @z42: TupOf<c2, Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}> -> Fix(w)}(tup_of(c1, Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}, ec1), tup_of(c2, Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}, ec2)); \{}} : @z22: TupOf<r1, Bk.Quan.Q1{}, Te2.Tup.Q1(bt, u1), Te2.Tup.Q12(w1, u2)> -> Fix(w)}(tup_of(r1, Bk.Quan.Q1{}, Te2.Tup.Q1(bt, u1), Te2.Tup.Q12(w1, u2), er1))

def words.two(xm: Maybe<&2, Sw.Two>, +p: Nat, +ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>,
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon())) == xm : Maybe<&2, Sw.Two>}, hb: K.Yes(Sw.Word.bit(bk, xm)), hr: K.Yes(Sw.Word.is_type(p, bk, Sw.Word.rest(bk, xm))),
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>, +ek: K.Yes(Te.is_eq.wcon(k)), +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>},
  z1: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Te2.Tup.Q1(bt, u1), Te2.Tup.Q12(w1, u2)}>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match xm:
    case None{}:
      K.ff(Fix(w), hb)
    case Some{Sw.Two{+F, +G}}:
      words.s1(p, ds, live, bk, sub, w, T, pw, F, G, hb, hr, k, bt, u1, w1, u2, ek, x1, hw, z1, SM.pair2(ds, live, bk, sub, T, Pg.Program.name.wcon(), F, G, ex), rec)

# a word typed at a type that Sw.Word.is_type passes is read, where its whole is, unchanged
def word_fix(n: Nat, +ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +hT: K.Yes(Sw.Word.is_type(n, bk, T)), -x: Word(n), h: {Pg.Program.unword(n, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(n)>}) -> Fix(w):
  match n:
    case 0n:
      {\{UW0: +k => +u => e => {\{TupOf: +q0 => +a => +b => +ex => _ => ea => eb => fix_eq(w, Bk.Term.Tup{q0, a, b}, ex, fix_tup(q0, a, b, q1_top(ds, T, q0, a, b, (%ex : TD.TypedD<ds, Nil{}, _, T>; pw), top(ds, live, bk, sub, T, Pg.Program.name.wnil(), hT)), fix_lab_eq(a, k, ea), fix_lab_eq(b, u, eb))); \{}} : @z2: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}> -> Fix(w)}(tup_of(w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}, e)); \{}} : @y2: UW0<B.Term.whole(By.nf(w))> -> Fix(w)}(uw0(B.Term.whole(By.nf(w)), x, h))
    case 1n++p:
      +t1 = Sw.Type.two(bk, Sw.Type.arm(bk, T, Pg.Program.name.wcon()))
      -t2 = Sw.Word.is_type(p, bk, Sw.Word.rest(bk, t1))
      {\{UWS: +k2 => +bt => +u1 => +w1 => +u2 => e2 => ek => x12 => hw => words.two(t1, p, ds, live, bk, sub, w, T, pw, {==}, K.and.l(Sw.Word.bit(bk, t1), t2, hT), K.and.r(Sw.Word.bit(bk, t1), t2, hT), k2, bt, u1, w1, u2, ek, x12, hw, tup_of(w, Bk.Quan.Q1{}, Bk.Term.Lab{k2}, Bk.Term.Tup{Bk.Quan.Q1{}, Te2.Tup.Q1(bt, u1), Te2.Tup.Q12(w1, u2)}, e2), w0 => T0 => pw0 => hT0 => x1 => h1 => word_fix(p, ds, live, bk, sub, w0, T0, pw0, hT0, x1, h1)); \{}} : @y3: UWS<p, B.Term.whole(By.nf(w))> -> Fix(w)}(uws(p, B.Term.whole(By.nf(w)), x, h))

def nil_fix(+ds: List<&2, Bk.Def>, +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, x: Top<T>, +k: List<&2, Word(8n)>, +ulab: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(u)) == Te2.Tup.Q1(k, ulab) : Bk.Term}) -> Fix(u):
  {\{TupOf: +q0 => +a => +b => +ex => _ => ea => eb => fix_eq(u, Bk.Term.Tup{q0, a, b}, ex, fix_tup(q0, a, b, q1_top(ds, T, q0, a, b, (%ex : TD.TypedD<ds, Nil{}, _, T>; pu), x), fix_lab_eq(a, k, ea), fix_lab_eq(b, ulab, eb))); \{}} : @z2: TupOf<u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}> -> Fix(u)}(tup_of(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}, e))

def BytesRec(o1: List<&2, Word(8n)>, ds: List<&2, Bk.Def>, bk: List<&2, Bk.Def>) -> Type:
  @+u0: Bk.Term -> @+D0: Bk.Term -> @pu0: TD.TypedD<ds, Nil{}, u0, D0> -> @hD0: K.Yes(Sw.Bytes.is_type(bk, D0)) -> @h0: {Pg.Program.unbytes(B.Term.whole(By.nf(u0))) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>} -> Fix(u0)

def con_fix.s1(+ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +F: Bk.Term, +G: Bk.Term,
  hwF: K.Yes(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F))), hbG: K.Yes(Sw.Bytes.is_type(bk, Sw.Type.form(bk, G))),
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>, +ek: K.Yes(Te.is_eq.con(k)), hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  z1: TupOf<u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Te2.Tup.Q12(rest, ulab)}>, x: SM.Pair2<ds, T, Pg.Program.name.con(), F, G>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match z1 x:
    case TupOf{+q1, +a1, +r1, +ex1, _, +ea1, er1} SM.Pair2{+A, +B, +C, +E, eT, _, cB, cC, _, +kG, _}:
      {\{TupOf: +q2 => +w0 => +c2 => +ex2 => _ => ew0 => ec2 => {\{TupOf: +q3 => +rest0 => +d3 => +ex3 => _ => erest0 => ed3 => fix_eq(u, Bk.Term.Tup{q1, a1, r1}, ex1, pair_fix(ds, q1, a1, r1, T, A, B, (%ex1 : TD.TypedD<ds, Nil{}, _, T>; pu), RW.eq_conv(ds, T, Te2.Sig.Q1(A, B), eT), pa => fix_lab_eq(a1, k, ea1), pr => fix_eq(r1, Bk.Term.Tup{q2, w0, c2}, ex2, pair_fix(ds, q2, w0, c2, Ev.Term.inst(B, a1), F, C, (%ex2 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(B, a1)>; pr), (%lab_is(a1, k, Pg.Program.name.con(), ea1, ek) : TD.ConvD<ds, Ev.Term.inst(B, _), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>; cB), pw0 => word_fix(8n, ds, live, bk, sub, w0, Sw.Type.form(bk, F), RW.at_conv(ds, w0, F, Sw.Type.form(bk, F), pw0, SM.form(ds, live, bk, sub, F)), hwF, x8, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(w0)), w, ew0) : {Pg.Program.unword(8n, _) == Some{x8} : Maybe<&2, Word(8n)>}; hw)), pc2 => fix_eq(c2, Bk.Term.Tup{q3, rest0, d3}, ex3, pair_fix(ds, q3, rest0, d3, Ev.Term.inst(C, w0), Ev.Term.inst(G, w0), Ev.Term.subst(E, Con{w0, Nil{}}, 1n), (%ex3 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(C, w0)>; pc2), TD.ConvD.subst(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{w0, Nil{}}, 0n), prest0 => rec(rest0, Sw.Type.form(bk, G), at_closed(ds, live, bk, sub, rest0, G, w0, kG, prest0), hbG, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(rest0)), rest, erest0) : {Pg.Program.unbytes(_) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}; hr)), pd3 => fix_lab_eq(d3, ulab, ed3))))))); \{}} : @z32: TupOf<c2, Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}> -> Fix(u)}(tup_of(c2, Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}, ec2)); \{}} : @z22: TupOf<r1, Bk.Quan.Q1{}, w, Te2.Tup.Q12(rest, ulab)> -> Fix(u)}(tup_of(r1, Bk.Quan.Q1{}, w, Te2.Tup.Q12(rest, ulab), er1))

def con_fix(+ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +F: Bk.Term, +G: Bk.Term,
  hwF: K.Yes(Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F))), hbG: K.Yes(Sw.Bytes.is_type(bk, Sw.Type.form(bk, G))),
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  e: {B.Term.whole(By.nf(u)) == Te2.Tup.Lab(k, w, rest, ulab) : Bk.Term},
  +ek: K.Yes(Te.is_eq.con(k)), hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  x: SM.Pair2<ds, T, Pg.Program.name.con(), F, G>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  con_fix.s1(ds, live, bk, sub, u, T, pu, F, G, hwF, hbG, k, w, rest, ulab, x8, o1, ek, hw, hr,
    tup_of(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Te2.Tup.Q12(rest, ulab)}, e), x, rec)

def list_is_con(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def list_tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      xs
    case Con{_, rest}:
      rest

def bytes.two(xm: Maybe<&2, Sw.Two>, +ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: K.Yes(Sw.Bytes.is_type(bk, D)),
  ex: {Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())) == xm : Maybe<&2, Sw.Two>}, +hc: K.Yes(Sw.Bytes.con(bk, xm, D)),
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  e: {B.Term.whole(By.nf(u)) == Te2.Tup.Lab(k, w, rest, ulab) : Bk.Term},
  +ek: K.Yes(Te.is_eq.con(k)), hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match xm:
    case None{}:
      K.ff(Fix(u), hc)
    case Some{Sw.Two{+F, +G}}:
      +t2 = Sw.Word.is_type(8n, bk, Sw.Type.form(bk, F))
      +t1 = Sw.Type.form(bk, G)
      con_fix(ds, live, bk, sub, u, D, pu, F, G,
        K.and.l(t2, Smi.Term.same(t1, D), hc),
        (%Equal.sym(Bk.Term, t1, D, Smp.term.eq(t1, D, K.and.r(t2, Smi.Term.same(t1, D), hc))) : K.Yes(Sw.Bytes.is_type(bk, _)); hD),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr, SM.pair2(ds, live, bk, sub, D, Pg.Program.name.con(), F, G, ex), rec)

# bytes typed at a type that Sw.Bytes.is_type passes are read, where their whole is, unchanged
def bytes_fix(o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +live: K.Yes(Cl.Book.is_live(ds)), +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: K.Yes(Sw.Bytes.is_type(bk, D)), h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Fix(u):
  match o:
    case Nil{}:
      {\{UB.nil: k => ulab => e => nil_fix(ds, u, D, pu, top(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil())), Sw.Bytes.con(bk, Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con())), D), hD)), k, ulab, e); \{UB.con: _ => _ => _ => _ => x8 => o1 => _ => _ => eo => _ => _ => K.ff(Fix(u), (%eo : {list_is_con(Word(8n), Nil{}) == list_is_con(Word(8n), _) : Bool}; {==})); \{}}} : @y2: UB<B.Term.whole(By.nf(u)), Nil{}> -> Fix(u)}(ub(B.Term.whole(By.nf(u)), o, h))
    case Con{+x0, +o0}:
      +t2 = Sw.Type.none(Sw.Type.arm(bk, D, Pg.Program.name.nil()))
      +t1 = Sw.Type.two(bk, Sw.Type.arm(bk, D, Pg.Program.name.con()))
      {\{UB.nil: k2 => ulab2 => e2 => nil_fix(ds, u, D, pu, top(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(t2, Sw.Bytes.con(bk, t1, D), hD)), k2, ulab2, e2); \{UB.con: k2 => w => rest => ulab2 => x82 => o12 => e2 => ek => eo2 => hw => hr => bytes.two(t1, ds, live, bk, sub, u, D, pu, hD, {==}, K.and.r(t2, Sw.Bytes.con(bk, t1, D), hD), k2, w, rest, ulab2, x82, o12, e2, ek, hw, hr, (%eo2 : BytesRec(list_tail(Word(8n), _), ds, bk); (u0 => D0 => pu0 => hD0 => h0 => bytes_fix(o0, ds, live, bk, sub, u0, D0, pu0, hD0, h0)))); \{}}} : @y3: UB<B.Term.whole(By.nf(u)), Con{x0, o0}> -> Fix(u)}(ub(B.Term.whole(By.nf(u)), o, h))

