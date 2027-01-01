# Build: the halts that the readers of bytes force to be pairs of Q1 (O3b)
# ========================================================================
#
# Program.unbytes and Program.unword read pairs of Q1 only. A term typed at a type that Fo.Bytes.is_type (or
# Fo.Word.is_type, Fo.Bit.is_type) passes is read at pairs whose types are Sig{Q1, ..}: two pairs that fit one type have one
# quantity (SameSig). So where unbytes reads the whole of its nf, it reads its nf, unchanged.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Program/impl.bend as Pg
import ../../../Theory/swaps.bend as Sw
import ../../../Theory/form.bend as Fo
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
import ../../../Theory/proofs/read_terms.bend as Rt
import ../../../Book/proofs/view_term.bend as Vt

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

def no_some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, A>, Bool, m => K.Maybe.is(A, m), None{}, Some{x}, h))

type TupOf<-x: Bk.Term, -q: Bk.Quan, -y: Bk.Term, -z: Bk.Term> is Data:
  TupOf{q0: Bk.Quan, a: Bk.Term, b: Bk.Term, ex: {x == Bk.Term.Tup{q0, a, b} : Bk.Term}, eq: {Cd.Quan.whole(q0) == q : Bk.Quan}, ea: {B.Term.whole(By.nf(a)) == y : Bk.Term}, eb: {B.Term.whole(By.nf(b)) == z : Bk.Term}}

# x, whose whole of nf is the label k, is that label
def lab_of(x: Bk.Term, -k: List<&2, Word(8n)>, e: {B.Term.whole(By.nf(x)) == Bk.Term.Lab{k} : Bk.Term}) -> {x == Bk.Term.Lab{k} : Bk.Term}:
  Vt.term.at.f(13n, Bool, x, v => is_lab(B.Term.whole(By.nf(v))), _ => False{},
    v => fl => {B.Term.whole(By.nf(v)) == Bk.Term.Lab{k} : Bk.Term} -> {is_lab(B.Term.whole(By.nf(v))) == fl : Bool} -> {v == Bk.Term.Lab{k} : Bk.Term},
    +v => h => e0 => K.ff({v == Bk.Term.Lab{k} : Bk.Term}, Equal.trans(Bool, False{}, is_lab(B.Term.whole(By.nf(v))), True{}, Equal.sym(Bool, is_lab(B.Term.whole(By.nf(v))), False{}, e0), Equal.cong(Bk.Term, Bool, is_lab, B.Term.whole(By.nf(v)), Bk.Term.Lab{k}, h))),
    {==}, _ => h => _ => h)(e, {==})

# x, whose whole of nf is a pair, is a pair, of parts whose wholes of nf are those of the pair
def tup_of(x: Bk.Term, -q: Bk.Quan, -y: Bk.Term, -z: Bk.Term, +e: {B.Term.whole(By.nf(x)) == Bk.Term.Tup{q, y, z} : Bk.Term}) -> TupOf<x, q, y, z>:
  Vt.term.at.f(10n, Bool, x, v => is_tup(B.Term.whole(By.nf(v))), _ => False{},
    v => fl => @+h: {B.Term.whole(By.nf(v)) == Bk.Term.Tup{q, y, z} : Bk.Term} -> {is_tup(B.Term.whole(By.nf(v))) == fl : Bool} -> TupOf<v, q, y, z>,
    +v => h => e0 => K.ff(TupOf<v, q, y, z>, Equal.trans(Bool, False{}, is_tup(B.Term.whole(By.nf(v))), True{}, Equal.sym(Bool, is_tup(B.Term.whole(By.nf(v))), False{}, e0), Equal.cong(Bk.Term, Bool, is_tup, B.Term.whole(By.nf(v)), Bk.Term.Tup{q, y, z}, h))),
    {==}, +q0 => +a => +b => +h => _ => TupOf{q0, a, b, {==},
      Equal.cong(Bk.Term, Bk.Quan, s => RW.Tup.q(s), B.Term.whole(By.nf(Bk.Term.Tup{q0, a, b})), Bk.Term.Tup{q, y, z}, h),
      Equal.cong(Bk.Term, Bk.Term, s => RW.Tup.a(s), B.Term.whole(By.nf(Bk.Term.Tup{q0, a, b})), Bk.Term.Tup{q, y, z}, h),
      Equal.cong(Bk.Term, Bk.Term, s => RW.Tup.b(s), B.Term.whole(By.nf(Bk.Term.Tup{q0, a, b})), Bk.Term.Tup{q, y, z}, h)})(e, {==})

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
      no_some(List<&2, Word(8n)>, UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>, x, h)
    case True{} None{} _:
      no_some(List<&2, Word(8n)>, UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>, x, h)
    case False{} _ _:
      no_some(List<&2, Word(8n)>, UB<Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, x>, x, h)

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
      no_some(Word(1n+p), UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>, x, h)
    case True{} None{} _:
      no_some(Word(1n+p), UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>, x, h)
    case False{} _ _:
      no_some(Word(1n+p), UWS<p, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}>, x, h)

def ub.go(-s: Bk.Term, r: Rt.Bytes<s>, -x: List<&2, Word(8n)>, h: {Pg.Program.unbytes(s) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> UB<s, x>:
  match r:
    case Rt.Nought{+k, +u, +e}:
      UB.nil{k, u, Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}, s, e)}
    case Rt.More{+k, +w, +rest, +u, +e, _}:
      %e : UB<_, x>
      ub.con(k, w, rest, u, x, Bool.and(Sd.Name.is_eq(k, Pg.Program.name.con()), Sd.Name.is_eq(u, Pg.Program.name.unit())), Pg.Program.unword(8n, w), Pg.Program.unbytes(rest), {==}, {==}, {==}, (%Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{u}}}}, s, e) : {Pg.Program.unbytes(_) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}; h))
    case Rt.No{_, _, +h0}:
      no_some(List<&2, Word(8n)>, UB<s, x>, x, (%h0 : {_ == Some{x} : Maybe<&2, List<&2, Word(8n)>>}; h))

def ub(s: Bk.Term, -x: List<&2, Word(8n)>, h: {Pg.Program.unbytes(s) == Some{x} : Maybe<&2, List<&2, Word(8n)>>}) -> UB<s, x>:
  ub.go(s, Rt.bytes(s), x, h)

def uw0.go(-s: Bk.Term, r: Rt.Bare<s>, -x: Word(0n), h: {Pg.Program.unword(0n, s) == Some{x} : Maybe<&2, Word(0n)>}) -> UW0<s>:
  match r:
    case Rt.Bare{+k, +u, +e}:
      UW0{k, u, Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}}, s, e)}
    case Rt.BareNo{_, +h0}:
      no_some(Word(0n), UW0<s>, x, (%h0 : {_ == Some{x} : Maybe<&2, Word(0n)>}; h))

def uw0(s: Bk.Term, -x: Word(0n), h: {Pg.Program.unword(0n, s) == Some{x} : Maybe<&2, Word(0n)>}) -> UW0<s>:
  uw0.go(s, Rt.is_bare(s), x, h)

def uws.go(+p: Nat, -s: Bk.Term, r: Rt.Bits<p, s>, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, s) == Some{x} : Maybe<&2, Word(1n+p)>}) -> UWS<p, s>:
  match r:
    case Rt.Bits{+k, +bt, +u1, +w, +u2, +e}:
      %e : UWS<p, _>
      uws.con(p, k, bt, u1, w, u2, x, Bool.and(Bool.and(Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(u1, Pg.Program.name.unit())), Sd.Name.is_eq(u2, Pg.Program.name.unit())), Pg.Program.unbit(bt), Pg.Program.unword(p, w), {==}, {==}, {==}, (%Equal.sym(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Lab{u2}}}}, s, e) : {Pg.Program.unword(1n+p, _) == Some{x} : Maybe<&2, Word(1n+p)>}; h))
    case Rt.BitsNo{_, +h0}:
      no_some(Word(1n+p), UWS<p, s>, x, (%h0 : {_ == Some{x} : Maybe<&2, Word(1n+p)>}; h))

def uws(+p: Nat, s: Bk.Term, -x: Word(1n+p), h: {Pg.Program.unword(1n+p, s) == Some{x} : Maybe<&2, Word(1n+p)>}) -> UWS<p, s>:
  uws.go(p, s, Rt.is_bits(p, s), x, h)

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

def top.none(m: Maybe<Bk.Term>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, e: {Fo.Type.arm(bk, T, k) == m : Maybe<Bk.Term>}, h: {Fo.Type.none(m) == True{} : Bool}) -> Top<T>:
  match m:
    case None{}:
      K.ff(Top<T>, h)
    case Some{+X}:
      top.arm(ds, T, k, X, SM.arm(T, ds, live, bk, sub, k, X, e))

def top(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +T: Bk.Term, +k: List<&2, Word(8n)>, h: {Fo.Type.none(Fo.Type.arm(bk, T, k)) == True{} : Bool}) -> Top<T>:
  top.none(Fo.Type.arm(bk, T, k), ds, live, bk, sub, T, k, {==}, h)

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
def at_closed(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +t: Bk.Term, +G: Bk.Term, +f: Bk.Term, kG: {Th.Term.is_closed(G, 0n) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, t, Ev.Term.inst(G, f)>) -> TD.TypedD<ds, Nil{}, t, Fo.Type.form(bk, G)>:
  RW.at_conv(ds, t, G, Fo.Type.form(bk, G), (%Equal.sym(Bk.Term, G, Ev.Term.subst(G, Con{f, Nil{}}, 0n), MS.closed_any(G, Con{f, Nil{}}, 0n, kG)) : TD.TypedD<ds, Nil{}, t, _>; p), SM.form(ds, live, bk, sub, G))

# Words
# -----

def word0.tup(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, hT: {Fo.Type.none(Fo.Type.arm(bk, T, Pg.Program.name.wnil())) == True{} : Bool}, +k: List<&2, Word(8n)>, +u: List<&2, Word(8n)>, z: TupOf<w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}>) -> Fix(w):
  match z:
    case TupOf{+q0, +a, +b, +ex, _, ea, eb}:
      fix_eq(w, Bk.Term.Tup{q0, a, b}, ex, fix_tup(q0, a, b, q1_top(ds, T, q0, a, b, (%ex : TD.TypedD<ds, Nil{}, _, T>; pw), top(ds, live, bk, sub, T, Pg.Program.name.wnil(), hT)), fix_lab_eq(a, k, ea), fix_lab_eq(b, u, eb)))

def word0.of(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, hT: {Fo.Type.none(Fo.Type.arm(bk, T, Pg.Program.name.wnil())) == True{} : Bool}, y: UW0<B.Term.whole(By.nf(w))>) -> Fix(w):
  match y:
    case UW0{+k, +u, e}:
      word0.tup(ds, live, bk, sub, w, T, pw, hT, k, u, tup_of(w, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{u}, e))

def WordRec(p: Nat, ds: List<&2, Bk.Def>, bk: List<&2, Bk.Def>) -> Type:
  @+w0: Bk.Term -> @+T0: Bk.Term -> @pw0: TD.TypedD<ds, Nil{}, w0, T0> -> @hT0: {Fo.Word.is_type(p, bk, T0) == True{} : Bool} -> @x1: Word(p) -> @h1: {Pg.Program.unword(p, B.Term.whole(By.nf(w0))) == Some{x1} : Maybe<&2, Word(p)>} -> Fix(w0)

def tup_elim(+u: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, -R: Type, z: TupOf<u, q, x, y>, k: @+q0: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @+ex: {u == Bk.Term.Tup{q0, a, b} : Bk.Term} -> @+eq: {Cd.Quan.whole(q0) == q : Bk.Quan} -> @+ea: {B.Term.whole(By.nf(a)) == x : Bk.Term} -> @+eb: {B.Term.whole(By.nf(b)) == y : Bk.Term} -> R) -> R:
  match z:
    case TupOf{+q0, +a, +b, +ex, +eq, +ea, +eb}: k(q0, a, b, ex, eq, ea, eb)

def tup_use(+u: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +y: Bk.Term, +e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{q, x, y} : Bk.Term}, -R: Type, k: @+q0: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> @+ex: {u == Bk.Term.Tup{q0, a, b} : Bk.Term} -> @+eq: {Cd.Quan.whole(q0) == q : Bk.Quan} -> @+ea: {B.Term.whole(By.nf(a)) == x : Bk.Term} -> @+eb: {B.Term.whole(By.nf(b)) == y : Bk.Term} -> R) -> R:
  tup_elim(u, q, x, y, R, tup_of(u, q, x, y, e), k)

# a 2-field constructor term (k, (f1, (f2, u))) typed at T via SM.Pair2 is fixed when f1 and f2 are
def pair2_fix(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds),
  +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, +cn: List<&2, Word(8n)>, +F: Bk.Term, +G: Bk.Term,
  +k: List<&2, Word(8n)>, +v1: Bk.Term, +v2: Bk.Term, +ulab: List<&2, Word(8n)>,
  +e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, v1, Bk.Term.Tup{Bk.Quan.Q1{}, v2, Bk.Term.Lab{ulab}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, cn) == True{} : Bool}, x: SM.Pair2<ds, T, cn, F, G>,
  kf: @+f1: Bk.Term -> @pf1: TD.TypedD<ds, Nil{}, f1, Fo.Type.form(bk, F)> -> @ef1: {B.Term.whole(By.nf(f1)) == v1 : Bk.Term} -> Fix(f1),
  kg: @+f2: Bk.Term -> @pf2: TD.TypedD<ds, Nil{}, f2, Fo.Type.form(bk, G)> -> @ef2: {B.Term.whole(By.nf(f2)) == v2 : Bk.Term} -> Fix(f2)) -> Fix(u):
  match x:
    case SM.Pair2{+A, +B, +C, +E, eT, _, cB, cC, _, +kG, _}:
      tup_use(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, v1, Bk.Term.Tup{Bk.Quan.Q1{}, v2, Bk.Term.Lab{ulab}}}, e, Fix(u),
        +q1 => +a1 => +r1 => +ex1 => _ => +ea1 => +er1 =>
          tup_use(r1, Bk.Quan.Q1{}, v1, Bk.Term.Tup{Bk.Quan.Q1{}, v2, Bk.Term.Lab{ulab}}, er1, Fix(u),
            +q2 => +c1 => +c2 => +ex2 => _ => +ec1 => +ec2 =>
              tup_use(c2, Bk.Quan.Q1{}, v2, Bk.Term.Lab{ulab}, ec2, Fix(u),
                +q3 => +f2 => +d3 => +ex3 => _ => +ef2 => ed3 =>
                  fix_eq(u, Bk.Term.Tup{q1, a1, r1}, ex1, pair_fix(ds, q1, a1, r1, T, A, B, (%ex1 : TD.TypedD<ds, Nil{}, _, T>; pu), RW.eq_conv(ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}, eT),
                    pa => fix_lab_eq(a1, k, ea1),
                    pr => fix_eq(r1, Bk.Term.Tup{q2, c1, c2}, ex2, pair_fix(ds, q2, c1, c2, Ev.Term.inst(B, a1), F, C, (%ex2 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(B, a1)>; pr),
                      (%lab_is(a1, k, cn, ea1, ek) : TD.ConvD<ds, Ev.Term.inst(B, _), Bk.Term.Sig{Bk.Quan.Q1{}, F, C}>; cB),
                      pc1 => kf(c1, RW.at_conv(ds, c1, F, Fo.Type.form(bk, F), pc1, SM.form(ds, live, bk, sub, F)), ec1),
                      pc2 => fix_eq(c2, Bk.Term.Tup{q3, f2, d3}, ex3, pair_fix(ds, q3, f2, d3, Ev.Term.inst(C, c1), Ev.Term.inst(G, c1), Ev.Term.subst(E, Con{c1, Nil{}}, 1n), (%ex3 : TD.TypedD<ds, Nil{}, _, Ev.Term.inst(C, c1)>; pc2),
                        TD.ConvD.subst(ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, G, E}, cC, Con{c1, Nil{}}, 0n),
                        pf2 => kg(f2, at_closed(ds, live, bk, sub, f2, G, c1, kG, pf2), ef2),
                        pd3 => fix_lab_eq(d3, ulab, ed3))))))))))

def nil_fix(+ds: List<&2, Bk.Def>, +u: Bk.Term, +T: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, T>, x: Top<T>, +k: List<&2, Word(8n)>, +ulab: List<&2, Word(8n)>, +e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}} : Bk.Term}) -> Fix(u):
  tup_use(u, Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Lab{ulab}, e, Fix(u),
    +q0 => +a => +b => +ex => _ => ea => eb =>
      fix_eq(u, Bk.Term.Tup{q0, a, b}, ex, fix_tup(q0, a, b, q1_top(ds, T, q0, a, b, (%ex : TD.TypedD<ds, Nil{}, _, T>; pu), x), fix_lab_eq(a, k, ea), fix_lab_eq(b, ulab, eb))))

def words.two(xm: Maybe<&2, Fo.Two>, +p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>,
  ex: {Fo.Type.two(bk, Fo.Type.arm(bk, T, Pg.Program.name.wcon())) == xm : Maybe<&2, Fo.Two>}, hb: {Fo.Word.bit(bk, xm) == True{} : Bool}, hr: {Fo.Word.is_type(p, bk, Fo.Word.rest(bk, xm)) == True{} : Bool},
  +k: List<&2, Word(8n)>, +bt: List<&2, Word(8n)>, +u1: List<&2, Word(8n)>, +w1: Bk.Term, +u2: List<&2, Word(8n)>,
  +e: {B.Term.whole(By.nf(w)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, Bk.Term.Tup{Bk.Quan.Q1{}, w1, Bk.Term.Lab{u2}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == True{} : Bool}, +x1: Word(p), hw: {Pg.Program.unword(p, w1) == Some{x1} : Maybe<&2, Word(p)>}, rec: WordRec(p, ds, bk)) -> Fix(w):
  match xm:
    case None{}:
      K.ff(Fix(w), hb)
    case Some{Fo.Two{+F, +G}}:
      pair2_fix(ds, live, bk, sub, w, T, pw, Pg.Program.name.wcon(), F, G, k, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{bt}, Bk.Term.Lab{u1}}, w1, u2, e, ek, SM.pair2(ds, live, bk, sub, T, Pg.Program.name.wcon(), F, G, ex),
        +c1 => pc1 => ec1 => nil_fix(ds, c1, Fo.Type.form(bk, F), pc1, top(ds, live, bk, sub, Fo.Type.form(bk, F), Pg.Program.name.true(), K.and.l(Fo.Type.none(Fo.Type.arm(bk, Fo.Type.form(bk, F), Pg.Program.name.true())), Fo.Type.none(Fo.Type.arm(bk, Fo.Type.form(bk, F), Pg.Program.name.false())), hb)), bt, u1, ec1),
        +w0 => pw0 => ew0 => rec(w0, Fo.Type.form(bk, G), pw0, hr, x1, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(w0)), w1, ew0) : {Pg.Program.unword(p, _) == Some{x1} : Maybe<&2, Word(p)>}; hw)))

def words.of(+p: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +hT: {Fo.Word.is_type(1n+p, bk, T) == True{} : Bool}, y: UWS<p, B.Term.whole(By.nf(w))>, rec: WordRec(p, ds, bk)) -> Fix(w):
  match y:
    case UWS{+k, +bt, +u1, +w1, +u2, +e, +ek, +x1, hw}:
      +tw = Fo.Type.two(bk, Fo.Type.arm(bk, T, Pg.Program.name.wcon()))
      words.two(tw, p, ds, live, bk, sub, w, T, pw, {==},
        K.and.l(Fo.Word.bit(bk, tw), Fo.Word.is_type(p, bk, Fo.Word.rest(bk, tw)), hT),
        K.and.r(Fo.Word.bit(bk, tw), Fo.Word.is_type(p, bk, Fo.Word.rest(bk, tw)), hT),
        k, bt, u1, w1, u2, e, ek, x1, hw, rec)

# a word typed at a type that Fo.Word.is_type passes is read, where its whole is, unchanged
def word_fix(n: Nat, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +w: Bk.Term, +T: Bk.Term, pw: TD.TypedD<ds, Nil{}, w, T>, +hT: {Fo.Word.is_type(n, bk, T) == True{} : Bool}, +x: Word(n), h: {Pg.Program.unword(n, B.Term.whole(By.nf(w))) == Some{x} : Maybe<&2, Word(n)>}) -> Fix(w):
  match n:
    case 0n:
      word0.of(ds, live, bk, sub, w, T, pw, hT, uw0(B.Term.whole(By.nf(w)), x, h))
    case 1n++p:
      words.of(p, ds, live, bk, sub, w, T, pw, hT, uws(p, B.Term.whole(By.nf(w)), x, h), w0 => T0 => pw0 => hT0 => x1 => h1 => word_fix(p, ds, live, bk, sub, w0, T0, pw0, hT0, x1, h1))

# Bytes
# -----

def BytesRec(o: List<&2, Word(8n)>, ds: List<&2, Bk.Def>, bk: List<&2, Bk.Def>) -> Type:
  @+u0: Bk.Term -> @+D0: Bk.Term -> @pu0: TD.TypedD<ds, Nil{}, u0, D0> -> @hD0: {Fo.Bytes.is_type(bk, D0) == True{} : Bool} -> @h0: {Pg.Program.unbytes(B.Term.whole(By.nf(u0))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>} -> Fix(u0)

def list_is_con(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{_, _}: True{}

def list_tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: Nil{}
    case Con{_, rest}: rest

def con_fix(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +F: Bk.Term, +G: Bk.Term,
  +hwF: {Fo.Word.is_type(8n, bk, Fo.Type.form(bk, F)) == True{} : Bool}, +hbG: {Fo.Bytes.is_type(bk, Fo.Type.form(bk, G)) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  +e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  x: SM.Pair2<ds, D, Pg.Program.name.con(), F, G>, rec: BytesRec(o1, ds, bk)) -> Fix(u):
  pair2_fix(ds, live, bk, sub, u, D, pu, Pg.Program.name.con(), F, G, k, w, rest, ulab, e, ek, x,
    +w0 => pw0 => ew0 => word_fix(8n, ds, live, bk, sub, w0, Fo.Type.form(bk, F), pw0, hwF, x8, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(w0)), w, ew0) : {Pg.Program.unword(8n, _) == Some{x8} : Maybe<&2, Word(8n)>}; hw)),
    +rest0 => prest0 => erest0 => rec(rest0, Fo.Type.form(bk, G), prest0, hbG, (%Equal.sym(Bk.Term, B.Term.whole(By.nf(rest0)), rest, erest0) : {Pg.Program.unbytes(_) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>}; hr)))

def bytes.two(xm: Maybe<&2, Fo.Two>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Fo.Bytes.is_type(bk, D) == True{} : Bool},
  ex: {Fo.Type.two(bk, Fo.Type.arm(bk, D, Pg.Program.name.con())) == xm : Maybe<&2, Fo.Two>}, +hc: {Fo.Bytes.con(bk, xm, D) == True{} : Bool},
  +k: List<&2, Word(8n)>, +w: Bk.Term, +rest: Bk.Term, +ulab: List<&2, Word(8n)>, +x8: Word(8n), +o1: List<&2, Word(8n)>,
  +e: {B.Term.whole(By.nf(u)) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, w, Bk.Term.Tup{Bk.Quan.Q1{}, rest, Bk.Term.Lab{ulab}}}} : Bk.Term},
  +ek: {Sd.Name.is_eq(k, Pg.Program.name.con()) == True{} : Bool}, hw: {Pg.Program.unword(8n, w) == Some{x8} : Maybe<&2, Word(8n)>}, hr: {Pg.Program.unbytes(rest) == Some{o1} : Maybe<&2, List<&2, Word(8n)>>},
  rec: BytesRec(o1, ds, bk)) -> Fix(u):
  match xm:
    case None{}: K.ff(Fix(u), hc)
    case Some{Fo.Two{+F, +G}}:
      con_fix(ds, live, bk, sub, u, D, pu, F, G,
        K.and.l(Fo.Word.is_type(8n, bk, Fo.Type.form(bk, F)), Sw.Term.is_eq(Fo.Type.form(bk, G), D), hc),
        (%Equal.sym(Bk.Term, Fo.Type.form(bk, G), D, ST.term.eq(Fo.Type.form(bk, G), D, K.and.r(Fo.Word.is_type(8n, bk, Fo.Type.form(bk, F)), Sw.Term.is_eq(Fo.Type.form(bk, G), D), hc))) : {Fo.Bytes.is_type(bk, _) == True{} : Bool}; hD),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr, SM.pair2(ds, live, bk, sub, D, Pg.Program.name.con(), F, G, ex), rec)

def bytes.of_nil(+ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Fo.Bytes.is_type(bk, D) == True{} : Bool}, y: UB<B.Term.whole(By.nf(u)), Nil{}>) -> Fix(u):
  match y:
    case UB.nil{+k, +ulab, +e}:
      nil_fix(ds, u, D, pu, top(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(Fo.Type.none(Fo.Type.arm(bk, D, Pg.Program.name.nil())), Fo.Bytes.con(bk, Fo.Type.two(bk, Fo.Type.arm(bk, D, Pg.Program.name.con())), D), hD)), k, ulab, e)
    case UB.con{_, _, _, _, +x8, +o1, _, _, eo, _, _}:
      K.ff(Fix(u), Equal.cong(List<&2, Word(8n)>, Bool, xs => list_is_con(Word(8n), xs), Nil{}, Con{x8, o1}, eo))

def bytes.of_con(+x0: Word(8n), +o0: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Fo.Bytes.is_type(bk, D) == True{} : Bool}, y: UB<B.Term.whole(By.nf(u)), Con{x0, o0}>, rec: BytesRec(o0, ds, bk)) -> Fix(u):
  match y:
    case UB.nil{+k, +ulab, +e}:
      nil_fix(ds, u, D, pu, top(ds, live, bk, sub, D, Pg.Program.name.nil(), K.and.l(Fo.Type.none(Fo.Type.arm(bk, D, Pg.Program.name.nil())), Fo.Bytes.con(bk, Fo.Type.two(bk, Fo.Type.arm(bk, D, Pg.Program.name.con())), D), hD)), k, ulab, e)
    case UB.con{+k, +w, +rest, +ulab, +x8, +o1, +e, +ek, eo, hw, hr}:
      bytes.two(Fo.Type.two(bk, Fo.Type.arm(bk, D, Pg.Program.name.con())), ds, live, bk, sub, u, D, pu, hD, {==},
        K.and.r(Fo.Type.none(Fo.Type.arm(bk, D, Pg.Program.name.nil())), Fo.Bytes.con(bk, Fo.Type.two(bk, Fo.Type.arm(bk, D, Pg.Program.name.con())), D), hD),
        k, w, rest, ulab, x8, o1, e, ek, hw, hr,
        (%Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => list_tail(Word(8n), xs), Con{x0, o0}, Con{x8, o1}, eo) : BytesRec(_, ds, bk); rec))

# bytes typed at a type that Fo.Bytes.is_type passes are read, where their whole is, unchanged
def bytes_fix(o: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +live: {Cl.Book.is_live(ds) == True{} : Bool}, +bk: List<&2, Bk.Def>, +sub: SM.Sub(bk, ds), +u: Bk.Term, +D: Bk.Term, pu: TD.TypedD<ds, Nil{}, u, D>, +hD: {Fo.Bytes.is_type(bk, D) == True{} : Bool}, h: {Pg.Program.unbytes(B.Term.whole(By.nf(u))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) -> Fix(u):
  match o:
    case Nil{}:
      bytes.of_nil(ds, live, bk, sub, u, D, pu, hD, ub(B.Term.whole(By.nf(u)), Nil{}, h))
    case Con{+x0, +o0}:
      bytes.of_con(x0, o0, ds, live, bk, sub, u, D, pu, hD, ub(B.Term.whole(By.nf(u)), Con{x0, o0}, h), u0 => D0 => pu0 => hD0 => h0 => bytes_fix(o0, ds, live, bk, sub, u0, D0, pu0, hD0, h0))

