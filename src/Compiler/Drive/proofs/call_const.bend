# Calls: a def that is a constant
# ===============================
#
# Build gives the constant x for a def of the body v (Fc.Term.const) only when v is a
# label or a constructor of such terms. Then K's code of the def gives the value of v,
# and x stands for it.
#
# val_pack.bend is imported only for the fill of a law of val_spec.bend.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/pick.bend as P
import ../../Naive/proofs/nodes.bend as N
import ../../Naive/proofs/peak.bend as Pk
import ../../Naive/proofs/const.bend as Co
import ../../Naive/proofs/ghost.bend as Gh
import ../../Naive/proofs/sigs.bend as Sg
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./val_spec.bend as Vs
import ./val_pack.bend as Vp
import ./info_spec.bend as Is
import ./call_on.bend as O
import ./call_defs.bend as Df
import ../../../Book/proofs/view_term.bend as Vb
import ../../Flow/proofs/view.bend as Vf
import ../../../Shared/proofs/nums.bend as Nu

# The value of a constant
# -----------------------

# the constant x is the value y, as a constant and as a value of Flow
def Den(+ds: List<&2, Bk.Def>, +x: Fl.Val, -y: Cd.Val) -> Data:
  K.P2({D.Imm.den(Bw.Book.made(ds), x) == Some{y} : Maybe<&2, Cd.Val>}, {D.Val.den(D.Env{ds, Nil{}}, x) == Some{y} : Maybe<&2, Cd.Val>})

# the list x of constants is the fields ys, and v is what follows the label of a
# constructor with these fields
def Row(+ds: List<&2, Bk.Def>, +x: Fl.Val, -v: Bk.Term) -> Data:
  Sigma<&2, &2, Cd.Val, ys => K.P2({D.Val.den(D.Env{ds, Nil{}}, x) == Some{ys} : Maybe<&2, Cd.Val>}, K.P2({Ks.Val.are_terms(ys) == True{} : Bool}, {Sp.Val.of(v) == D.K.row(ys) : Cd.Val}))>

# what x is: a constant, or (in) what follows a label
def Dn(in: Bool, +ds: List<&2, Bk.Def>, +x: Fl.Val, -v: Bk.Term) -> Data:
  match in:
    case True{}:
      Row(ds, x, v)
    case False{}:
      Den(ds, x, Sp.Val.of(v))

def lab.row(b: Bool, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +x: Fl.Val, +e: {Sd.Name.is_eq(k, Pg.Program.name.unit()) == b : Bool}, h: {Fc.Fields.end(b) == Some{x} : Maybe<&2, Fl.Val>}) -> Row(ds, x, Bk.Term.Lab{k}):
  match b:
    case True{}:
      %Sk.some.inj(Fl.Val, Fl.Val.nil{}, x, h) : Row(ds, _, Bk.Term.Lab{k})
      (Cd.Val.nil{}, {==}, {==}, Equal.cong(List<&2, Word(8n)>, Cd.Val, z => Cd.Val.lab{z}, k, Pg.Program.name.unit(), Np.name.eq(k, Pg.Program.name.unit(), e)))
    case False{}:
      Sk.none.some(Fl.Val, Row(ds, x, Bk.Term.Lab{k}), x, h)

# the value of a term is no list
def of.term(t: Bk.Term) -> {Ks.Val.is_term(Sp.Val.of(t)) == True{} : Bool}:
  Vb.term.at.f(Nu.n19(), Bool, t, z => Ks.Val.is_term(Sp.Val.of(z)), _ => True{}, _ => r => {r == True{} : Bool}, _ => {==}, {==}, Unit{})

def con.row.of(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +x: Fl.Val, +y: Fl.Val, +da: Den(ds, x, Sp.Val.of(a)), +rb: Row(ds, y, b)) -> Row(ds, Fl.Val.con{x, y}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}):
  (_, +ea) = da
  (+ys, +ey, +ty, +ry) = rb
  +E = {D.Env{ds, Nil{}} : D.Env}
  (Cd.Val.con{Sp.Val.of(a), ys},
    (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, x), Some{Sp.Val.of(a)}, ea) : {Cd.Atom.vals.con(_, D.Val.den(E, y)) == Some{Cd.Val.con{Sp.Val.of(a), ys}} : Maybe<&2, Cd.Val>};
      (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, y), Some{ys}, ey) : {Cd.Atom.vals.con(Some{Sp.Val.of(a)}, _) == Some{Cd.Val.con{Sp.Val.of(a), ys}} : Maybe<&2, Cd.Val>}; {==}
        : {Cd.Atom.vals.con(Some{Sp.Val.of(a)}, D.Val.den(E, y)) == Some{Cd.Val.con{Sp.Val.of(a), ys}} : Maybe<&2, Cd.Val>})
      : {D.Val.den(E, Fl.Val.con{x, y}) == Some{Cd.Val.con{Sp.Val.of(a), ys}} : Maybe<&2, Cd.Val>}),
    (%Equal.sym(Bool, Ks.Val.is_term(Sp.Val.of(a)), True{}, of.term(a)) : {Bool.and(_, Ks.Val.are_terms(ys)) == True{} : Bool}; ty : {Ks.Val.are_terms(Cd.Val.con{Sp.Val.of(a), ys}) == True{} : Bool}),
    Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), z}, Sp.Val.of(b), D.K.row(ys), ry))

# a value without a cell means the same as a constant and as a value
def flat.den(p: Fl.Val, +ds: List<&2, Bk.Def>, +x: Fl.Val, +y: Cd.Val, h: {Fc.Val.flat(p) == Some{x} : Maybe<&2, Fl.Val>}, d: {D.Val.den(D.Env{ds, Nil{}}, p) == Some{y} : Maybe<&2, Cd.Val>}) -> Den(ds, x, y):
  match p:
    case Fl.Val.ctor{+k, +vs}:
      Vf.val.at.f(11n, Maybe<&2, Fl.Val>, vs, z => Fc.Val.flat(Fl.Val.ctor{k, z}), _ => None{},
        z => r => @h0: {r == Some{x} : Maybe<&2, Fl.Val>} -> @d0: {D.Val.den(D.Env{ds, Nil{}}, Fl.Val.ctor{k, z}) == Some{y} : Maybe<&2, Cd.Val>} -> Den(ds, x, y),
        _ => h0 => _ => Sk.none.some(Fl.Val, Den(ds, x, y), x, h0), {==},
        h0 => +d0 => (%Sk.some.inj(Fl.Val, Fl.Val.ctor{k, Fl.Val.nil{}}, x, h0) : Den(ds, _, y); (d0, d0)))(h, d)
    case Fl.Val.nat{+n}:
      +dd = d
      %Sk.some.inj(Fl.Val, Fl.Val.nat{n}, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.u32{+n}:
      +dd = d
      %Sk.some.inj(Fl.Val, Fl.Val.u32{n}, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.word{+n, +w}:
      +dd = d
      %Sk.some.inj(Fl.Val, Fl.Val.word{n, w}, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.lab{_}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.rfl{}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.opq{}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.tup{_, _, _}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.odd{_}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.fun{_, _}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.exp{_, _}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.nil{}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)
    case Fl.Val.con{_, _}:
      Sk.none.some(Fl.Val, Den(ds, x, y), x, h)

def ctor.den.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +vs: Fl.Val, +x: Fl.Val, h: {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{x} : Maybe<&2, Fl.Val>}, +r: Row(ds, vs, b)) -> Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b})):
  (+ys, +ey, +ty, +ry) = r
  %Equal.sym(Cd.Val, Sp.Val.of(b), D.K.row(ys), ry) : Den(ds, x, Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, _})
  flat.den(Fl.Val.pack(k, vs), ds, x, D.K.ctor(k, ys), h, Vs.val.pack(D.Env{ds, Nil{}}, k, vs, ys, ey, ty))

def con.row(ma: Maybe<&2, Fl.Val>, mb: Maybe<&2, Fl.Val>, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +x: Fl.Val, +ea: {Fc.Term.const(a, False{}) == ma : Maybe<&2, Fl.Val>}, +eb: {Fc.Term.const(b, True{}) == mb : Maybe<&2, Fl.Val>},
  h: {Fc.Fields.con(ma, mb) == Some{x} : Maybe<&2, Fl.Val>}, ha: @+y: Fl.Val -> {Fc.Term.const(a, False{}) == Some{y} : Maybe<&2, Fl.Val>} -> Den(ds, y, Sp.Val.of(a)), hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> Row(ds, y, b)) -> Row(ds, x, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}):
  match ma mb:
    case Some{+xa} Some{+xb}:
      %Sk.some.inj(Fl.Val, Fl.Val.con{xa, xb}, x, h) : Row(ds, _, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})
      con.row.of(ds, a, b, xa, xb, ha(xa, ea), hb(xb, eb))
    case Some{_} None{}:
      Sk.none.some(Fl.Val, Row(ds, x, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), x, h)
    case None{} _:
      Sk.none.some(Fl.Val, Row(ds, x, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), x, h)

def ctor.den(m: Maybe<&2, Fl.Val>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +x: Fl.Val, +e: {Fc.Term.const(b, True{}) == m : Maybe<&2, Fl.Val>}, h: {Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == Some{x} : Maybe<&2, Fl.Val>},
  hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> Row(ds, y, b)) -> Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b})):
  match m:
    case Some{+vs}:
      ctor.den.of(ds, k, b, vs, x, h, hb(vs, e))
    case None{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b})), x, h)

# the constant x of the term v
def den(v: Bk.Term, +in: Bool, +ds: List<&2, Bk.Def>, +x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> Dn(in, ds, x, v):
  match v in:
    case Bk.Term.Lab{+k} True{}:
      lab.row(Sd.Name.is_eq(k, Pg.Program.name.unit()), ds, k, x, {==}, h)
    case Bk.Term.Lab{+k} False{}:
      %Sk.some.inj(Fl.Val, Fl.Val.lab{k}, x, h) : Den(ds, _, Cd.Val.lab{k})
      ({==}, {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b} True{}:
      con.row(Fc.Term.const(a, False{}), Fc.Term.const(b, True{}), ds, a, b, x, {==}, {==}, h, y => e => den(a, False{}, ds, y, e), y => e => den(b, True{}, ds, y, e))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}), x, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{t0}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{t0}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{+t0, +t1}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{t0, t1}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{t0}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{+t0, +t1}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{t0, t1}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{+t0, +t1}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{t0, t1}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{t0}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{t0}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +b} False{}:
      ctor.den(Fc.Term.const(b, True{}), ds, k, b, x, {==}, h, y => e => den(b, True{}, ds, y, e))
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{t0, t1, t2}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b})), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, Den(ds, x, Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{t0, t1, t2}, b})), x, h)
    case Bk.Term.Var{+t0} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Var{t0}), x, h)
    case Bk.Term.Ref{+t0} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Ref{t0}), x, h)
    case Bk.Term.Ann{+t0, +t1} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Ann{t0, t1}), x, h)
    case Bk.Term.Let{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Let{t0, t1, t2}), x, h)
    case Bk.Term.Typ{+t0} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Typ{t0}), x, h)
    case Bk.Term.Min{+t0, +t1} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Min{t0, t1}), x, h)
    case Bk.Term.All{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.All{t0, t1, t2}), x, h)
    case Bk.Term.Lam{+t0, +t1} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Lam{t0, t1}), x, h)
    case Bk.Term.App{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.App{t0, t1, t2}), x, h)
    case Bk.Term.Sig{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Sig{t0, t1, t2}), x, h)
    case Bk.Term.Prj{+t0} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Prj{t0}), x, h)
    case Bk.Term.Enu{+t0} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Enu{t0}), x, h)
    case Bk.Term.Mat{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Mat{t0, t1, t2}), x, h)
    case Bk.Term.Efq{} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Efq{}), x, h)
    case Bk.Term.Eql{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Eql{t0, t1, t2}), x, h)
    case Bk.Term.Rfl{} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Rfl{}), x, h)
    case Bk.Term.Rwt{+t0, +t1, +t2} +i0:
      Sk.none.some(Fl.Val, Dn(i0, ds, x, Bk.Term.Rwt{t0, t1, t2}), x, h)

# The code of a constant
# ----------------------

# v is made of labels and pairs of the quantity Q1
def is_const(v: Bk.Term) -> Bool:
  match v:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}:
      is_const(a) && is_const(b)
    case _:
      False{}

def tup.raw(a: Nv.Out, b: Nv.Out, +x: Cd.Val, +y: Cd.Val, ea: {Nv.Code.const(N.rw(a)) == Some{x} : Maybe<&2, Cd.Val>}, eb: {Nv.Code.const(N.rw(b)) == Some{y} : Maybe<&2, Cd.Val>}) ->
  {Nv.Tup.out(Bk.Quan.Q1{}, a, b) == Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, x, y}}) : Nv.Out}:
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Code.const(ra), Some{x}, ea) : {Nv.Tup.out.of(Nv.Tup.const(Bk.Quan.Q1{}, _, Nv.Code.const(rb)), Bk.Quan.Q1{}, sa, ca, ra, sb, cb, rb) == Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, x, y}}) : Nv.Out}
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Code.const(rb), Some{y}, eb) : {Nv.Tup.out.of(Nv.Tup.const(Bk.Quan.Q1{}, Some{x}, _), Bk.Quan.Q1{}, sa, ca, ra, sb, cb, rb) == Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, x, y}}) : Nv.Out}
      {==}

# the raw code of v is the constant that v is
def raw(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +h: {is_const(v) == True{} : Bool}) -> {Nv.Code.const(N.rw(Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      +oa = Nv.Term.out(sg, a, tn, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, tn, None{}, None{}, Nil{})
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)}}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, sg, tn, K.and.l(is_const(a), is_const(b), h)), raw(b, sg, tn, K.and.r(is_const(a), is_const(b), h)))) :
        {Nv.Code.const(N.rw(_)) == Some{Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, a, b})} : Maybe<&2, Cd.Val>}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Var{+t0}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Var{t0}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Var{t0})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Ref{+t0}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Ref{t0}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Ref{t0})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Ann{t0, t1}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Ann{t0, t1})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Let{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Let{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Typ{+t0}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Typ{t0}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Typ{t0})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Min{+t0, +t1}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Min{t0, t1}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Min{t0, t1})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.All{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.All{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Lam{+t0, +t1}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Lam{t0, t1}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Lam{t0, t1})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.App{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.App{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Sig{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Sig{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Prj{+t0}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Prj{t0}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Prj{t0})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Enu{+t0}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Enu{t0}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Enu{t0})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Mat{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Mat{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Efq{}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Efq{}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Efq{})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Eql{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Eql{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Rfl{}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Rfl{}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Rfl{})} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff({Nv.Code.const(N.rw(Nv.Term.out(sg, Bk.Term.Rwt{t0, t1, t2}, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(Bk.Term.Rwt{t0, t1, t2})} : Maybe<&2, Cd.Val>}, h)

# K builds the constant x
def lit.run(+kd: List<&2, Cd.Def>, +x: Cd.Val, +B: Nat, h: Pk.KB(kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), Nil{}), Cd.Step.done{x}, B)) -> Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{x} : Cd.Step}>:
  (+w, (+j, e), _) = h
  (1n+j, K.run.of(1n+j, kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), Nil{}), Cd.Step.done{x}, w, e))

def two.steps(+kd: List<&2, Cd.Def>, +x: Cd.Val, h: Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Cd.Code.lit{x}, P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{x} : Cd.Step}>) ->
  Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.cut{[Nv.Atom.e()], Cd.Code.lit{x}}}, P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{x} : Cd.Step}>:
  (+n, e) = h
  (2n+n, e)

# K's code of a def that is a constant gives the value of its body
def run(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +h: {is_const(v) == True{} : Bool}) -> Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, v), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>:
  match v:
    case Bk.Term.Lab{_}:
      (3n, {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      +oa = Nv.Term.out(sg, a, Nil{}, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, Nil{}, None{}, None{}, Nil{})
      +x = {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{x}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, sg, Nil{}, K.and.l(is_const(a), is_const(b), h)), raw(b, sg, Nil{}, K.and.r(is_const(a), is_const(b), h)))) :
        Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, _))}, P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{x} : Cd.Step}>
      two.steps(kd, x, lit.run(kd, x, Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Sp.Frames.words(Nil{}))), Co.lit.k(x, kd, P.en1(Cd.Val.nil{}), Nil{})))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})} : Cd.Step}>, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})} : Cd.Step}>, h)
    case Bk.Term.Var{+t0}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Var{t0}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Var{t0})} : Cd.Step}>, h)
    case Bk.Term.Ref{+t0}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Ref{t0}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Ref{t0})} : Cd.Step}>, h)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Ann{t0, t1}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Ann{t0, t1})} : Cd.Step}>, h)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Let{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Let{t0, t1, t2})} : Cd.Step}>, h)
    case Bk.Term.Typ{+t0}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Typ{t0}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Typ{t0})} : Cd.Step}>, h)
    case Bk.Term.Min{+t0, +t1}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Min{t0, t1}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Min{t0, t1})} : Cd.Step}>, h)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.All{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.All{t0, t1, t2})} : Cd.Step}>, h)
    case Bk.Term.Lam{+t0, +t1}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Lam{t0, t1}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Lam{t0, t1})} : Cd.Step}>, h)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.App{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.App{t0, t1, t2})} : Cd.Step}>, h)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Sig{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Sig{t0, t1, t2})} : Cd.Step}>, h)
    case Bk.Term.Prj{+t0}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Prj{t0}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Prj{t0})} : Cd.Step}>, h)
    case Bk.Term.Enu{+t0}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Enu{t0}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Enu{t0})} : Cd.Step}>, h)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Mat{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Mat{t0, t1, t2})} : Cd.Step}>, h)
    case Bk.Term.Efq{}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Efq{}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Efq{})} : Cd.Step}>, h)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Eql{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Eql{t0, t1, t2})} : Cd.Step}>, h)
    case Bk.Term.Rfl{}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Rfl{}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Rfl{})} : Cd.Step}>, h)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff(Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, Bk.Term.Rwt{t0, t1, t2}), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(Bk.Term.Rwt{t0, t1, t2})} : Cd.Step}>, h)

# What Build says
# ---------------

def con.is(ma: Maybe<&2, Fl.Val>, mb: Maybe<&2, Fl.Val>, +a: Bk.Term, +b: Bk.Term, -x: Fl.Val, +ea: {Fc.Term.const(a, False{}) == ma : Maybe<&2, Fl.Val>}, +eb: {Fc.Term.const(b, True{}) == mb : Maybe<&2, Fl.Val>}, h: {Fc.Fields.con(ma, mb) == Some{x} : Maybe<&2, Fl.Val>},
  ha: @+y: Fl.Val -> {Fc.Term.const(a, False{}) == Some{y} : Maybe<&2, Fl.Val>} -> {is_const(a) == True{} : Bool}, hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> {is_const(b) == True{} : Bool}) -> {is_const(a) && is_const(b) == True{} : Bool}:
  match ma mb:
    case Some{+xa} Some{+xb}:
      K.and.i(is_const(a), is_const(b), ha(xa, ea), hb(xb, eb))
    case Some{_} None{}:
      Sk.none.some(Fl.Val, {is_const(a) && is_const(b) == True{} : Bool}, x, h)
    case None{} _:
      Sk.none.some(Fl.Val, {is_const(a) && is_const(b) == True{} : Bool}, x, h)

def ctor.is(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +b: Bk.Term, -x: Fl.Val, +e: {Fc.Term.const(b, True{}) == m : Maybe<&2, Fl.Val>}, h: {Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == Some{x} : Maybe<&2, Fl.Val>},
  hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> {is_const(b) == True{} : Bool}) -> {is_const(b) == True{} : Bool}:
  match m:
    case Some{+vs}:
      hb(vs, e)
    case None{}:
      Sk.none.some(Fl.Val, {is_const(b) == True{} : Bool}, x, h)

def const.is(v: Bk.Term, +in: Bool, +x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> {is_const(v) == True{} : Bool}:
  match v in:
    case Bk.Term.Lab{_} True{}:
      {==}
    case Bk.Term.Lab{_} False{}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b} True{}:
      con.is(Fc.Term.const(a, False{}), Fc.Term.const(b, True{}), a, b, x, {==}, {==}, h, y => e => const.is(a, False{}, y, e), y => e => const.is(b, True{}, y, e))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{t0}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{t0}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{+t0, +t1}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{t0, t1}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{t0}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{+t0, +t1}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{t0, t1}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{+t0, +t1}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{t0, t1}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{t0}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{+t0}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{t0}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +b} False{}:
      ctor.is(Fc.Term.const(b, True{}), k, b, x, {==}, h, y => e => const.is(b, True{}, y, e))
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{+t0, +t1, +t2}, +b} False{}:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{t0, t1, t2}, b}) == True{} : Bool}, x, h)
    case Bk.Term.Var{+t0} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Var{t0}) == True{} : Bool}, x, h)
    case Bk.Term.Ref{+t0} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Ref{t0}) == True{} : Bool}, x, h)
    case Bk.Term.Ann{+t0, +t1} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Ann{t0, t1}) == True{} : Bool}, x, h)
    case Bk.Term.Let{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Let{t0, t1, t2}) == True{} : Bool}, x, h)
    case Bk.Term.Typ{+t0} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Typ{t0}) == True{} : Bool}, x, h)
    case Bk.Term.Min{+t0, +t1} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Min{t0, t1}) == True{} : Bool}, x, h)
    case Bk.Term.All{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.All{t0, t1, t2}) == True{} : Bool}, x, h)
    case Bk.Term.Lam{+t0, +t1} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Lam{t0, t1}) == True{} : Bool}, x, h)
    case Bk.Term.App{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.App{t0, t1, t2}) == True{} : Bool}, x, h)
    case Bk.Term.Sig{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Sig{t0, t1, t2}) == True{} : Bool}, x, h)
    case Bk.Term.Prj{+t0} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Prj{t0}) == True{} : Bool}, x, h)
    case Bk.Term.Enu{+t0} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Enu{t0}) == True{} : Bool}, x, h)
    case Bk.Term.Mat{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Mat{t0, t1, t2}) == True{} : Bool}, x, h)
    case Bk.Term.Efq{} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Efq{}) == True{} : Bool}, x, h)
    case Bk.Term.Eql{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Eql{t0, t1, t2}) == True{} : Bool}, x, h)
    case Bk.Term.Rfl{} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Rfl{}) == True{} : Bool}, x, h)
    case Bk.Term.Rwt{+t0, +t1, +t2} _:
      Sk.none.some(Fl.Val, {is_const(Bk.Term.Rwt{t0, t1, t2}) == True{} : Bool}, x, h)

# a constant is no function
def const.runs(v: Bk.Term, h: {is_const(v) == True{} : Bool}) -> {Nv.Term.is_fun(v) == False{} : Bool}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Var{+t0}:
      K.ff({Nv.Term.is_fun(Bk.Term.Var{t0}) == False{} : Bool}, h)
    case Bk.Term.Ref{+t0}:
      K.ff({Nv.Term.is_fun(Bk.Term.Ref{t0}) == False{} : Bool}, h)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff({Nv.Term.is_fun(Bk.Term.Ann{t0, t1}) == False{} : Bool}, h)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.Let{t0, t1, t2}) == False{} : Bool}, h)
    case Bk.Term.Typ{+t0}:
      K.ff({Nv.Term.is_fun(Bk.Term.Typ{t0}) == False{} : Bool}, h)
    case Bk.Term.Min{+t0, +t1}:
      K.ff({Nv.Term.is_fun(Bk.Term.Min{t0, t1}) == False{} : Bool}, h)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.All{t0, t1, t2}) == False{} : Bool}, h)
    case Bk.Term.Lam{+t0, +t1}:
      K.ff({Nv.Term.is_fun(Bk.Term.Lam{t0, t1}) == False{} : Bool}, h)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.App{t0, t1, t2}) == False{} : Bool}, h)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.Sig{t0, t1, t2}) == False{} : Bool}, h)
    case Bk.Term.Prj{+t0}:
      K.ff({Nv.Term.is_fun(Bk.Term.Prj{t0}) == False{} : Bool}, h)
    case Bk.Term.Enu{+t0}:
      K.ff({Nv.Term.is_fun(Bk.Term.Enu{t0}) == False{} : Bool}, h)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.Mat{t0, t1, t2}) == False{} : Bool}, h)
    case Bk.Term.Efq{}:
      K.ff({Nv.Term.is_fun(Bk.Term.Efq{}) == False{} : Bool}, h)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.Eql{t0, t1, t2}) == False{} : Bool}, h)
    case Bk.Term.Rfl{}:
      K.ff({Nv.Term.is_fun(Bk.Term.Rfl{}) == False{} : Bool}, h)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff({Nv.Term.is_fun(Bk.Term.Rwt{t0, t1, t2}) == False{} : Bool}, h)

def val.is(m: Maybe<&2, Fc.Body>) -> Bool:
  match m:
    case Some{Fc.Body.val{_}}:
      True{}
    case _:
      False{}

def val.of(m: Maybe<&2, Fc.Body>, d: Fl.Val) -> Fl.Val:
  match m:
    case Some{Fc.Body.val{x}}:
      x
    case _:
      d

def fit.val(ok: Bool, -z: Nat, -c: Cd.Def, -X: Type, -x: Fl.Val, h: {Fc.Body.fit(ok, z, c) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}) -> X:
  match ok:
    case True{}:
      K.ff(X, Equal.cong(Maybe<&2, Fc.Body>, Bool, m => val.is(m), Some{Fc.Body{z, c}}, Some{Fc.Body.val{x}}, h))
    case False{}:
      K.ff(X, Equal.cong(Maybe<&2, Fc.Body>, Bool, m => val.is(m), None{}, Some{Fc.Body.val{x}}, h))

def of.val(~limits: Cfg.Limits, copy: Bool, +c: Cd.Def, -X: Type, -x: Fl.Val, h: {Fc.Body.of(~limits, copy, c) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}) -> X:
  match copy:
    case True{}:
      K.ff(X, Equal.cong(Maybe<&2, Fc.Body>, Bool, m => val.is(m), Some{Fc.Body{1n+Cfg.limit(~Fc.Body.limit(limits)), c}}, Some{Fc.Body.val{x}}, h))
    case False{}:
      fit.val(Nat.is_le(Fc.Def.size(c), Cfg.limit(~Fc.Body.limit(limits))), Fc.Def.size(c), c, X, x, h)

def rec.fit.not_val(ok: Bool, -y: Nat, -c: Cd.Def) -> {val.is(Fc.Body.rec.fit(ok, y, c)) == False{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def rec.not_val(~limits: Cfg.Limits, r: Bool, +c: Cd.Def) -> {val.is(Fc.Body.rec.if(~limits, r, y => c)) == False{} : Bool}:
  match r:
    case True{}:
      rec.fit.not_val(Nat.is_le(Fc.Def.size(c), Cfg.limit(~Fc.Body.rec.limit(limits))), Fc.Def.size(c), c)
    case False{}:
      {==}

def body.val(~limits: Cfg.Limits, m: Maybe<&2, Fl.Val>, b: Bool, +copy: Bool, r: Unit -> Bool, +c: Cd.Def, +x: Fl.Val, h: {Fc.Body.const(m, u => Fc.Body.pick(~limits, b, copy, r, y => c)) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}) -> {m == Some{x} : Maybe<&2, Fl.Val>}:
  match m b:
    case Some{+y} _:
      Equal.cong(Maybe<&2, Fc.Body>, Maybe<&2, Fl.Val>, z => Some{val.of(z, y)}, Some{Fc.Body.val{y}}, Some{Fc.Body.val{x}}, h)
    case None{} True{}:
      of.val(~limits, copy, c, {None{} == Some{x} : Maybe<&2, Fl.Val>}, x, h)
    case None{} False{}:
      +q = r(Unit{})
      K.ff({None{} == Some{x} : Maybe<&2, Fl.Val>}, Equal.trans(Bool, False{}, val.is(Fc.Body.rec.if(~limits, q, y => c)), True{}, Equal.sym(Bool, val.is(Fc.Body.rec.if(~limits, q, y => c)), False{}, rec.not_val(~limits, q, c)),
        Equal.cong(Maybe<&2, Fc.Body>, Bool, z => val.is(z), Fc.Body.rec.if(~limits, q, y => c), Some{Fc.Body.val{x}}, h)))

def val.whole(v: Bk.Term, +hc: {is_const(v) == True{} : Bool}) -> {Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Cd.Val, Cd.Val.whole(Sp.Val.of(a)), Sp.Val.of(a), val.whole(a, K.and.l(is_const(a), is_const(b), hc))) : {Cd.Val.tup{Bk.Quan.Q1{}, _, Cd.Val.whole(Sp.Val.of(b))} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Cd.Val, Cd.Val.whole(Sp.Val.of(b)), Sp.Val.of(b), val.whole(b, K.and.r(is_const(a), is_const(b), hc))) : {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), _} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q0{}, a, b})) == Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}) : Cd.Val}, hc)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q2{}, a, b})) == Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}) : Cd.Val}, hc)
    case Bk.Term.Var{+t0}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Var{t0})) == Sp.Val.of(Bk.Term.Var{t0}) : Cd.Val}, hc)
    case Bk.Term.Ref{+t0}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Ref{t0})) == Sp.Val.of(Bk.Term.Ref{t0}) : Cd.Val}, hc)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Ann{t0, t1})) == Sp.Val.of(Bk.Term.Ann{t0, t1}) : Cd.Val}, hc)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Let{t0, t1, t2})) == Sp.Val.of(Bk.Term.Let{t0, t1, t2}) : Cd.Val}, hc)
    case Bk.Term.Typ{+t0}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Typ{t0})) == Sp.Val.of(Bk.Term.Typ{t0}) : Cd.Val}, hc)
    case Bk.Term.Min{+t0, +t1}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Min{t0, t1})) == Sp.Val.of(Bk.Term.Min{t0, t1}) : Cd.Val}, hc)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.All{t0, t1, t2})) == Sp.Val.of(Bk.Term.All{t0, t1, t2}) : Cd.Val}, hc)
    case Bk.Term.Lam{+t0, +t1}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Lam{t0, t1})) == Sp.Val.of(Bk.Term.Lam{t0, t1}) : Cd.Val}, hc)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.App{t0, t1, t2})) == Sp.Val.of(Bk.Term.App{t0, t1, t2}) : Cd.Val}, hc)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Sig{t0, t1, t2})) == Sp.Val.of(Bk.Term.Sig{t0, t1, t2}) : Cd.Val}, hc)
    case Bk.Term.Prj{+t0}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Prj{t0})) == Sp.Val.of(Bk.Term.Prj{t0}) : Cd.Val}, hc)
    case Bk.Term.Enu{+t0}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Enu{t0})) == Sp.Val.of(Bk.Term.Enu{t0}) : Cd.Val}, hc)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Mat{t0, t1, t2})) == Sp.Val.of(Bk.Term.Mat{t0, t1, t2}) : Cd.Val}, hc)
    case Bk.Term.Efq{}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Efq{})) == Sp.Val.of(Bk.Term.Efq{}) : Cd.Val}, hc)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Eql{t0, t1, t2})) == Sp.Val.of(Bk.Term.Eql{t0, t1, t2}) : Cd.Val}, hc)
    case Bk.Term.Rfl{}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Rfl{})) == Sp.Val.of(Bk.Term.Rfl{}) : Cd.Val}, hc)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff({Cd.Val.whole(Sp.Val.of(Bk.Term.Rwt{t0, t1, t2})) == Sp.Val.of(Bk.Term.Rwt{t0, t1, t2}) : Cd.Val}, hc)

def rcode.whole(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +hc: {is_const(v) == True{} : Bool}) -> {Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      +oa = Nv.Term.out(sg, a, Nil{}, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, Nil{}, None{}, None{}, Nil{})
      +x = {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{x}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, sg, Nil{}, K.and.l(is_const(a), is_const(b), hc)), raw(b, sg, Nil{}, K.and.r(is_const(a), is_const(b), hc)))) :
        {Cd.Code.whole(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, _))}) == Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, _))} : Cd.Code}
      Equal.cong(Cd.Val, Cd.Code, z => Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.cut{[Nv.Atom.e()], Cd.Code.lit{z}}}, Cd.Val.whole(x), x, val.whole(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, hc))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Tup{Bk.Quan.Q0{}, a, b})) == Sg.rcode(sg, k, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}) : Cd.Code}, hc)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Tup{Bk.Quan.Q2{}, a, b})) == Sg.rcode(sg, k, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}) : Cd.Code}, hc)
    case Bk.Term.Var{+t0}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Var{t0})) == Sg.rcode(sg, k, Bk.Term.Var{t0}) : Cd.Code}, hc)
    case Bk.Term.Ref{+t0}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Ref{t0})) == Sg.rcode(sg, k, Bk.Term.Ref{t0}) : Cd.Code}, hc)
    case Bk.Term.Ann{+t0, +t1}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Ann{t0, t1})) == Sg.rcode(sg, k, Bk.Term.Ann{t0, t1}) : Cd.Code}, hc)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Let{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.Let{t0, t1, t2}) : Cd.Code}, hc)
    case Bk.Term.Typ{+t0}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Typ{t0})) == Sg.rcode(sg, k, Bk.Term.Typ{t0}) : Cd.Code}, hc)
    case Bk.Term.Min{+t0, +t1}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Min{t0, t1})) == Sg.rcode(sg, k, Bk.Term.Min{t0, t1}) : Cd.Code}, hc)
    case Bk.Term.All{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.All{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.All{t0, t1, t2}) : Cd.Code}, hc)
    case Bk.Term.Lam{+t0, +t1}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Lam{t0, t1})) == Sg.rcode(sg, k, Bk.Term.Lam{t0, t1}) : Cd.Code}, hc)
    case Bk.Term.App{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.App{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.App{t0, t1, t2}) : Cd.Code}, hc)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Sig{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.Sig{t0, t1, t2}) : Cd.Code}, hc)
    case Bk.Term.Prj{+t0}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Prj{t0})) == Sg.rcode(sg, k, Bk.Term.Prj{t0}) : Cd.Code}, hc)
    case Bk.Term.Enu{+t0}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Enu{t0})) == Sg.rcode(sg, k, Bk.Term.Enu{t0}) : Cd.Code}, hc)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Mat{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.Mat{t0, t1, t2}) : Cd.Code}, hc)
    case Bk.Term.Efq{}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Efq{})) == Sg.rcode(sg, k, Bk.Term.Efq{}) : Cd.Code}, hc)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Eql{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.Eql{t0, t1, t2}) : Cd.Code}, hc)
    case Bk.Term.Rfl{}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Rfl{})) == Sg.rcode(sg, k, Bk.Term.Rfl{}) : Cd.Code}, hc)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K.ff({Cd.Code.whole(Sg.rcode(sg, k, Bk.Term.Rwt{t0, t1, t2})) == Sg.rcode(sg, k, Bk.Term.Rwt{t0, t1, t2}) : Cd.Code}, hc)

def with.const.run(fd: Bool, +k: List<&2, Word(8n)>, +c: Cd.Code, e: {Cd.Code.whole(c) == c : Cd.Code}) -> {Bw.Def.with(fd, Cd.Def.run{k, c}) == Cd.Def.run{k, c} : Cd.Def}:
  match fd:
    case False{}:
      {==}
    case True{}:
      Equal.cong(Cd.Code, Cd.Def, z => Cd.Def.run{k, z}, Cd.Code.whole(c), c, e)

# Build says that the def k is the constant x: it stands for a value y, which K's code of the
# def gives to any frames
def Const(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +x: Fl.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, y => K.P2(Den(ds, x, y), O.Gets(Bw.Book.made(ds), Cd.Step.jump(Cd.Def.find(Bw.Book.made(ds), k), kf), y, kf))>

def const.run(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +kf: List<&2, Cd.Frame>, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +hc: {is_const(v) == True{} : Bool},
  h: Sigma<&2, &2, Nat, n => {Cd.State.run(n, Bw.Book.made(ds), N.St(Sg.rcode(Nv.Sigs.of(ds), k, v), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>) -> O.Gets(Bw.Book.made(ds), Cd.Step.jump(Cd.Def.find(Bw.Book.made(ds), k), kf), Sp.Val.of(v), kf):
  (+n, e) = h
  +c = Sg.rcode(Nv.Sigs.of(ds), k, v)
  +f = Equal.trans(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Bw.Maybe.with(Bw.Book.found(ds), Cd.Def.find(Nv.Book.code(ds), k)), Some{Cd.Def.run{k, c}},
    Bw.find.made(ds, k),
    Equal.trans(Maybe<&2, Cd.Def>, Bw.Maybe.with(Bw.Book.found(ds), Cd.Def.find(Nv.Book.code(ds), k)), Some{Bw.Def.with(Bw.Book.found(ds), Cd.Def.run{k, c})}, Some{Cd.Def.run{k, c}},
      Equal.cong(Maybe<&2, Cd.Def>, Maybe<&2, Cd.Def>, z => Bw.Maybe.with(Bw.Book.found(ds), z), Cd.Def.find(Nv.Book.code(ds), k), Some{Cd.Def.run{k, c}}, Sg.find.run(ds, k, v, b, const.runs(v, hc))),
      Equal.cong(Cd.Def, Maybe<&2, Cd.Def>, z => Some{z}, Bw.Def.with(Bw.Book.found(ds), Cd.Def.run{k, c}), Cd.Def.run{k, c}, with.const.run(Bw.Book.found(ds), k, c, rcode.whole(v, Nv.Sigs.of(ds), k, hc)))))
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(Bw.Book.made(ds), k), Some{Cd.Def.run{k, c}}, f) : O.Gets(Bw.Book.made(ds), Cd.Step.jump(_, kf), Sp.Val.of(v), kf)
  O.gets.on(n, Bw.Book.made(ds), Cd.State{c, P.en1(Cd.Val.nil{}), Nil{}}, Sp.Val.of(v), kf, e)

def const.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +x: Fl.Val, +kf: List<&2, Cd.Frame>, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +h: {Fc.Term.const(v, False{}) == Some{x} : Maybe<&2, Fl.Val>}) -> Const(ds, k, x, kf):
  +hc = {const.is(v, False{}, x, h) : {is_const(v) == True{} : Bool}}
  (Sp.Val.of(v), den(v, False{}, ds, x, h), const.run(ds, k, v, kf, b, hc, run(v, Nv.Sigs.of(ds), k, Bw.Book.made(ds), hc)))

def const.found(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +x: Fl.Val, +b: {Is.Info.body(i) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}, +kf: List<&2, Cd.Frame>, f: Df.Found<ds, k>) -> Const(ds, k, x, kf):
  match f:
    case Df.Found.none{_, e}:
      Df.info.no(Const(ds, k, x, kf), i, Equal.trans(Maybe<&2, Fc.Info>, None{}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), None{}, Df.info.lookup(~limits, ds, k, None{}, e)), h))
    case Df.Found.def{+v, bv, _, e}:
      +j = Df.info(~limits, ds, k, v)
      +ij = {Df.info.inj(j, i, Equal.trans(Maybe<&2, Fc.Info>, Some{j}, D.Info.of(~limits, ds, k), Some{i}, Equal.sym(Maybe<&2, Fc.Info>, D.Info.of(~limits, ds, k), Some{j}, Df.info.lookup(~limits, ds, k, Some{Df.core(k, v)}, e)), h)) : {j == i : Fc.Info}}
      const.of(ds, k, v, x, kf, bv, body.val(~limits, Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Cfg.limit(~Fc.Term.limit(limits))))), Fc.Copy.is(k), Df.Rec(~limits, v, k), Df.code(ds, k, v), x,
        (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>})))

# FACT 1b: the constants
def const(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(~limits, ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +x: Fl.Val, +b: {Is.Info.body(i) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}, +kf: List<&2, Cd.Frame>) -> Const(ds, k, x, kf):
  const.found(~limits, ds, k, i, h, x, b, kf, Df.found(ds, k))
