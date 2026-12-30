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
  Vb.term.at.f(19n, Bool, t, z => Ks.Val.is_term(Sp.Val.of(z)), _ => True{}, _ => r => {r == True{} : Bool}, _ => {==}, {==}, Unit{})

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

# induction on Fc.Term.const(v, in) == Some{x}
def fc.con.step(ma: Maybe<&2, Fl.Val>, mb: Maybe<&2, Fl.Val>, +a: Bk.Term, +b: Bk.Term, +x: Fl.Val, -G: Bk.Term -> Bool -> Fl.Val -> Type,
  +ea: {Fc.Term.const(a, False{}) == ma : Maybe<&2, Fl.Val>}, +eb: {Fc.Term.const(b, True{}) == mb : Maybe<&2, Fl.Val>},
  h: {Fc.Fields.con(ma, mb) == Some{x} : Maybe<&2, Fl.Val>},
  ha: @+y: Fl.Val -> {Fc.Term.const(a, False{}) == Some{y} : Maybe<&2, Fl.Val>} -> G(a, False{}, y),
  hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> G(b, True{}, y),
  ht: @+xa: Fl.Val -> @+xb: Fl.Val -> G(a, False{}, xa) -> G(b, True{}, xb) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, Fl.Val.con{xa, xb})) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, x):
  match ma mb:
    case Some{+xa} Some{+xb}:
      %Sk.some.inj(Fl.Val, Fl.Val.con{xa, xb}, x, h) : G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, _)
      ht(xa, xb, ha(xa, ea), hb(xb, eb))
    case Some{_} None{}:
      Sk.none.some(Fl.Val, G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, x), x, h)
    case None{} _:
      Sk.none.some(Fl.Val, G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, x), x, h)

def fc.ctor.step(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +b: Bk.Term, +x: Fl.Val, -G: Bk.Term -> Bool -> Fl.Val -> Type,
  +e: {Fc.Term.const(b, True{}) == m : Maybe<&2, Fl.Val>},
  h: {Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == Some{x} : Maybe<&2, Fl.Val>},
  hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> G(b, True{}, y),
  hf: @+vs: Fl.Val -> {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{x} : Maybe<&2, Fl.Val>} -> G(b, True{}, vs) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}, False{}, x)) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}, False{}, x):
  match m:
    case Some{+vs}:
      hf(vs, h, hb(vs, e))
    case None{}:
      Sk.none.some(Fl.Val, G(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}, False{}, x), x, h)

def fc.tup.step(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, in: Bool, +x: Fl.Val, -G: Bk.Term -> Bool -> Fl.Val -> Type,
  h: {Fc.Term.const(Bk.Term.Tup{q, a, b}, in) == Some{x} : Maybe<&2, Fl.Val>},
  ha: @+y: Fl.Val -> {Fc.Term.const(a, False{}) == Some{y} : Maybe<&2, Fl.Val>} -> G(a, False{}, y),
  hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> G(b, True{}, y),
  ht: @+xa: Fl.Val -> @+xb: Fl.Val -> G(a, False{}, xa) -> G(b, True{}, xb) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, Fl.Val.con{xa, xb}),
  hf: @+k: List<&2, Word(8n)> -> @+vs: Fl.Val -> {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{x} : Maybe<&2, Fl.Val>} -> G(b, True{}, vs) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}, False{}, x)) -> G(Bk.Term.Tup{q, a, b}, in, x):
  match q in:
    case Bk.Quan.Q1{} True{}:
      +eq = Vb.term.at.f(19n, Maybe<&2, Fl.Val>, a,
        z => Fc.Term.const(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, True{}),
        z => Fc.Fields.con(Fc.Term.const(z, False{}), Fc.Term.const(b, True{})),
        z => r => {r == Fc.Fields.con(Fc.Term.const(z, False{}), Fc.Term.const(b, True{})) : Maybe<&2, Fl.Val>},
        _ => {==}, {==}, Unit{})
      fc.con.step(Fc.Term.const(a, False{}), Fc.Term.const(b, True{}), a, b, x, G, {==}, {==},
        Equal.trans(Maybe<&2, Fl.Val>, Fc.Fields.con(Fc.Term.const(a, False{}), Fc.Term.const(b, True{})), Fc.Term.const(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}), Some{x},
          Equal.sym(Maybe<&2, Fl.Val>, Fc.Term.const(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}), Fc.Fields.con(Fc.Term.const(a, False{}), Fc.Term.const(b, True{})), eq), h),
        ha, hb, ht)
    case Bk.Quan.Q1{} False{}:
      Vb.term.at.f(13n, Maybe<&2, Fl.Val>, a, z => Fc.Term.const(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, False{}), _ => None{},
        z => r => @h0: {r == Some{x} : Maybe<&2, Fl.Val>} -> G(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, False{}, x),
        z => h0 => Sk.none.some(Fl.Val, G(Bk.Term.Tup{Bk.Quan.Q1{}, z, b}, False{}, x), x, h0), {==},
        k => h0 => fc.ctor.step(Fc.Term.const(b, True{}), k, b, x, G, {==}, h0, hb, vs => f0 => g0 => hf(k, vs, f0, g0)))(h)
    case Bk.Quan.Q0{} +i0:
      Sk.none.some(Fl.Val, G(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, i0, x), x, h)
    case Bk.Quan.Q2{} +i0:
      Sk.none.some(Fl.Val, G(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}, i0, x), x, h)

def fc.lab.step(+k: List<&2, Word(8n)>, in: Bool, +x: Fl.Val, -G: Bk.Term -> Bool -> Fl.Val -> Type,
  h: {Fc.Term.const(Bk.Term.Lab{k}, in) == Some{x} : Maybe<&2, Fl.Val>},
  hl_t: @+y: Fl.Val -> {Fc.Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit())) == Some{y} : Maybe<&2, Fl.Val>} -> G(Bk.Term.Lab{k}, True{}, y),
  hl_f: G(Bk.Term.Lab{k}, False{}, Fl.Val.lab{k})) -> G(Bk.Term.Lab{k}, in, x):
  match in:
    case True{}:
      hl_t(x, h)
    case False{}:
      %Sk.some.inj(Fl.Val, Fl.Val.lab{k}, x, h) : G(Bk.Term.Lab{k}, False{}, _)
      hl_f

def fc.const.ind(~G: Bk.Term -> Bool -> Fl.Val -> Type,
  ~hl_t: @+k: List<&2, Word(8n)> -> @+y: Fl.Val -> {Fc.Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit())) == Some{y} : Maybe<&2, Fl.Val>} -> G(Bk.Term.Lab{k}, True{}, y),
  ~hl_f: @+k: List<&2, Word(8n)> -> G(Bk.Term.Lab{k}, False{}, Fl.Val.lab{k}),
  ~ht_t: @+a: Bk.Term -> @+b: Bk.Term -> @+xa: Fl.Val -> @+xb: Fl.Val -> G(a, False{}, xa) -> G(b, True{}, xb) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, True{}, Fl.Val.con{xa, xb}),
  ~ht_f: @+k: List<&2, Word(8n)> -> @+b: Bk.Term -> @+vs: Fl.Val -> @+y: Fl.Val -> {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{y} : Maybe<&2, Fl.Val>} -> G(b, True{}, vs) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, b}, False{}, y),
  v: Bk.Term, +in: Bool, +x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> G(v, in, x):
  Vb.term.tup.ind(~(z => @+i: Bool -> @+y: Fl.Val -> {Fc.Term.const(z, i) == Some{y} : Maybe<&2, Fl.Val>} -> G(z, i, y)),
    ~(t => ih => i => y => h0 =>
      Vb.term.at.f2(10n, 13n, Maybe<&2, Fl.Val>, t, z => Fc.Term.const(z, i), _ => None{},
        z => r => Vb.Tup.Sub(~(w => @+i0: Bool -> @+y0: Fl.Val -> {Fc.Term.const(w, i0) == Some{y0} : Maybe<&2, Fl.Val>} -> G(w, i0, y0)), z) -> {r == Some{y} : Maybe<&2, Fl.Val>} -> G(z, i, y),
        z => _ => h1 => Sk.none.some(Fl.Val, G(z, i, y), y, h1), {==},
        q => a => b => ih0 => h1 => ih0(G(Bk.Term.Tup{q, a, b}, i, y), iha => ihb =>
          fc.tup.step(q, a, b, i, y, G, h1,
            ya => ea => iha(False{}, ya, ea),
            yb => eb => ihb(True{}, yb, eb),
            xa => xb => ga => gb => ht_t(a, b, xa, xb, ga, gb),
            k => vs => f0 => gb => ht_f(k, b, vs, y, f0, gb))),
        k => _ => h1 => fc.lab.step(k, i, y, G, h1, y1 => e1 => hl_t(k, y1, e1), hl_f(k)))(ih, h0)), v)(in, x, h)

# the constant x of the term v
def den(v: Bk.Term, +in: Bool, +ds: List<&2, Bk.Def>, +x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> Dn(in, ds, x, v):
  fc.const.ind(~(z => i => y => @+d0: List<&2, Bk.Def> -> Dn(i, d0, y, z)),
    ~(k => y => e => d0 => lab.row(Sd.Name.is_eq(k, Pg.Program.name.unit()), d0, k, y, {==}, e)),
    ~(_ => _ => ({==}, {==})),
    ~(a => b => xa => xb => da => rb => d0 => con.row.of(d0, a, b, xa, xb, da(d0), rb(d0))),
    ~(k => b => vs => y => f0 => rb => d0 => ctor.den.of(d0, k, b, vs, y, f0, rb(d0))), v, in, x, h)(ds)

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

def const.tup(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -G: Bk.Term -> Type, +h: {is_const(Bk.Term.Tup{q, a, b}) == True{} : Bool},
  ht: @+ha: {is_const(a) == True{} : Bool} -> @+hb: {is_const(b) == True{} : Bool} -> @+hc: {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == True{} : Bool} -> G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b})) -> G(Bk.Term.Tup{q, a, b}):
  match q:
    case Bk.Quan.Q1{}:
      ht(K.and.l(is_const(a), is_const(b), h), K.and.r(is_const(a), is_const(b), h), h)
    case Bk.Quan.Q0{}:
      K.ff(G(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}), h)
    case Bk.Quan.Q2{}:
      K.ff(G(Bk.Term.Tup{Bk.Quan.Q2{}, a, b}), h)

def const.ind(~G: Bk.Term -> Type,
  ~hl: @+k: List<&2, Word(8n)> -> G(Bk.Term.Lab{k}),
  ~ht: @+a: Bk.Term -> @+b: Bk.Term -> @+ha: {is_const(a) == True{} : Bool} -> @+hb: {is_const(b) == True{} : Bool} -> @+hc: {is_const(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == True{} : Bool} -> G(a) -> G(b) -> G(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
  v: Bk.Term, +h: {is_const(v) == True{} : Bool}) -> G(v):
  Vb.term.tup.ind(~(z => {is_const(z) == True{} : Bool} -> G(z)),
    ~(t => ih => h0 =>
      Vb.term.at.f2(10n, 13n, Bool, t, z => is_const(z), _ => False{},
        z => r => Vb.Tup.Sub(~(w => {is_const(w) == True{} : Bool} -> G(w)), z) -> {r == True{} : Bool} -> G(z),
        z => _ => h1 => K.ff(G(z), h1), {==},
        q => a => b => ih0 => h1 => ih0(G(Bk.Term.Tup{q, a, b}), iha => ihb =>
          const.tup(q, a, b, G, h1, ha => hb => hc => ht(a, b, ha, hb, hc, iha(ha), ihb(hb)))),
        k => _ => _ => hl(k))(ih, h0)), v)(h)

def tup.raw(a: Nv.Out, b: Nv.Out, +x: Cd.Val, +y: Cd.Val, ea: {Nv.Code.const(N.rw(a)) == Some{x} : Maybe<&2, Cd.Val>}, eb: {Nv.Code.const(N.rw(b)) == Some{y} : Maybe<&2, Cd.Val>}) ->
  {Nv.Tup.out(Bk.Quan.Q1{}, a, b) == Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, x, y}}) : Nv.Out}:
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Code.const(ra), Some{x}, ea) : {Nv.Tup.out.of(Nv.Tup.const(Bk.Quan.Q1{}, _, Nv.Code.const(rb)), Bk.Quan.Q1{}, sa, ca, ra, sb, cb, rb) == Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, x, y}}) : Nv.Out}
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Code.const(rb), Some{y}, eb) : {Nv.Tup.out.of(Nv.Tup.const(Bk.Quan.Q1{}, Some{x}, _), Bk.Quan.Q1{}, sa, ca, ra, sb, cb, rb) == Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, x, y}}) : Nv.Out}
      {==}

# the raw code of v is the constant that v is
def raw(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +h: {is_const(v) == True{} : Bool}) -> {Nv.Code.const(N.rw(Nv.Term.out(sg, v, tn, None{}, None{}, Nil{}))) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}:
  const.ind(~(z => @+s0: Nm.Trie<Nv.Sig> -> @+t0: List<&2, Bool> -> {Nv.Code.const(N.rw(Nv.Term.out(s0, z, t0, None{}, None{}, Nil{}))) == Some{Sp.Val.of(z)} : Maybe<&2, Cd.Val>}),
    ~(_ => _ => _ => {==}),
    ~(a => b => _ => _ => _ => ea => eb => s0 => t0 =>
      +oa = Nv.Term.out(s0, a, t0, None{}, None{}, Nil{})
      +ob = Nv.Term.out(s0, b, t0, None{}, None{}, Nil{})
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)}}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), ea(s0, t0), eb(s0, t0))) :
        {Nv.Code.const(N.rw(_)) == Some{Sp.Val.of(Bk.Term.Tup{Bk.Quan.Q1{}, a, b})} : Maybe<&2, Cd.Val>}
      {==}), v, h)(sg, tn)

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
  const.ind(~(z => @+s0: Nm.Trie<Nv.Sig> -> @+k0: List<&2, Word(8n)> -> @+d0: List<&2, Cd.Def> -> Sigma<&2, &2, Nat, n => {Cd.State.run(n, d0, N.St(Sg.rcode(s0, k0, z), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(z)} : Cd.Step}>),
    ~(_ => _ => _ => _ => (3n, {==})),
    ~(a => b => ha => hb => _ => _ => _ => s0 => k0 => d0 =>
      +oa = Nv.Term.out(s0, a, Nil{}, None{}, None{}, Nil{})
      +ob = Nv.Term.out(s0, b, Nil{}, None{}, None{}, Nil{})
      +x = {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{x}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, s0, Nil{}, ha), raw(b, s0, Nil{}, hb))) :
        Sigma<&2, &2, Nat, n => {Cd.State.run(n, d0, N.St(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k0}, _))}, P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{x} : Cd.Step}>
      two.steps(d0, x, lit.run(d0, x, Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Sp.Frames.words(Nil{}))), Co.lit.k(x, d0, P.en1(Cd.Val.nil{}), Nil{})))), v, h)(sg, k, kd)

# What Build says
# ---------------

def const.is(v: Bk.Term, +in: Bool, +x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> {is_const(v) == True{} : Bool}:
  fc.const.ind(~(z => _ => _ => {is_const(z) == True{} : Bool}),
    ~(_ => _ => _ => {==}),
    ~(_ => {==}),
    ~(a => b => _ => _ => ha => hb => K.and.i(is_const(a), is_const(b), ha, hb)),
    ~(_ => _ => _ => _ => _ => hb => hb), v, in, x, h)

# a constant is no function
def const.runs(v: Bk.Term, h: {is_const(v) == True{} : Bool}) -> {Nv.Term.is_fun(v) == False{} : Bool}:
  const.ind(~(z => {Nv.Term.is_fun(z) == False{} : Bool}), ~(_ => {==}), ~(_ => _ => _ => _ => _ => _ => _ => {==}), v, h)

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
  const.ind(~(z => {Cd.Val.whole(Sp.Val.of(z)) == Sp.Val.of(z) : Cd.Val}),
    ~(_ => {==}),
    ~(a => b => _ => _ => _ => wa => wb =>
      %Equal.sym(Cd.Val, Cd.Val.whole(Sp.Val.of(a)), Sp.Val.of(a), wa) : {Cd.Val.tup{Bk.Quan.Q1{}, _, Cd.Val.whole(Sp.Val.of(b))} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Cd.Val, Cd.Val.whole(Sp.Val.of(b)), Sp.Val.of(b), wb) : {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), _} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      {==}), v, hc)

def rcode.whole(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +hc: {is_const(v) == True{} : Bool}) -> {Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}:
  const.ind(~(z => @+s0: Nm.Trie<Nv.Sig> -> @+k0: List<&2, Word(8n)> -> {Cd.Code.whole(Sg.rcode(s0, k0, z)) == Sg.rcode(s0, k0, z) : Cd.Code}),
    ~(_ => _ => _ => {==}),
    ~(a => b => ha => hb => h1 => _ => _ => s0 => k0 =>
      +oa = Nv.Term.out(s0, a, Nil{}, None{}, None{}, Nil{})
      +ob = Nv.Term.out(s0, b, Nil{}, None{}, None{}, Nil{})
      +x = {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{x}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, s0, Nil{}, ha), raw(b, s0, Nil{}, hb))) :
        {Cd.Code.whole(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k0}, _))}) == Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k0}, _))} : Cd.Code}
      Equal.cong(Cd.Val, Cd.Code, z => Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.cut{[Nv.Atom.e()], Cd.Code.lit{z}}}, Cd.Val.whole(x), x, val.whole(Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, h1))), v, hc)(sg, k)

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
