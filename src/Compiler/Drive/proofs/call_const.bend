# Calls: a def that is a constant
# ===============================
#
# Build gives the constant x for a def of the body v (Fc.Term.const) only when v is a
# label or a constructor of such terms. Then K's code of the def gives the value of v,
# and x stands for it.
#
# val_pack.bend is imported only for the fill of a law of val_spec.bend.

import Base
import ../../../Shared/shared.bend as Sd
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../Flat/proofs/terms.bend as Te
import ../../Select/proofs/terms.bend as Te2
import ../../Build/proofs/terms.bend as Te3
import ./terms.bend as Te4
import ../../Naive/proofs/terms.bend as Te5

# The value of a constant
# -----------------------

def const.rw(sg: Nm.Trie<Nv.Sig>, v: Bk.Term, tn: List<&2, Bool>) -> Maybe<&2, Cd.Val>:
  Nv.Code.const(N.rw(Te.out.of2(sg, v, tn)))

def ff.No(-v: Bk.Term, h: {False{} == True{} : Bool}) -> K1.No(Nv.Term.is_fun(v)):
  K1.ff(K1.No(Nv.Term.is_fun(v)), h)

def run.St(n: Nat, kd: List<&2, Cd.Def>, sg: Nm.Trie<Nv.Sig>, k: List<&2, Word(8n)>, v: Bk.Term) -> Cd.Step:
  Cd.State.run(n, kd, N.St(Sg.rcode(sg, k, v), P.en1(Cd.Val.nil{}), Nil{}))

def some.no(-X: Type, -x: Fl.Val, e: {None{} == Some{x} : Maybe<&2, Fl.Val>}) -> X:
  K1.ff(X, Equal.cong(Maybe<&2, Fl.Val>, Bool, z => By.maybe(Fl.Val, z, m => Bool, False{}, _ => True{}), None{}, Some{x}, e))

def some.inj(+x: Fl.Val, -y: Fl.Val, e: {Some{x} == Some{y} : Maybe<&2, Fl.Val>}) -> {x == y : Fl.Val}:
  Equal.cong(Maybe<&2, Fl.Val>, Fl.Val, z => By.maybe(Fl.Val, z, m => Fl.Val, x, x2 => x2), Some{x}, Some{y}, e)

# the constant x is the value y, as a constant and as a value of Flow
def Den(+ds: List<&2, Bk.Def>, +x: Fl.Val, -y: Cd.Val) -> Data:
  K1.P2({D.Imm.den(Bw.Book.made(ds), x) == Some{y} : Maybe<&2, Cd.Val>}, {D.Val.den(D.Env{ds, Nil{}}, x) == Some{y} : Maybe<&2, Cd.Val>})

# the list x of constants is the fields ys, and v is what follows the label of a
# constructor with these fields
def Row(+ds: List<&2, Bk.Def>, +x: Fl.Val, -v: Bk.Term) -> Data:
  Sigma<&2, &2, Cd.Val, ys => K1.P2({D.Val.den(D.Env{ds, Nil{}}, x) == Some{ys} : Maybe<&2, Cd.Val>}, K1.P2(K1.Yes(Ks.Val.are_terms(ys)), {Sp.Val.of(v) == D.K.row(ys) : Cd.Val}))>

# what x is: a constant, or (in) what follows a label
def Dn(in: Bool, +ds: List<&2, Bk.Def>, +x: Fl.Val, -v: Bk.Term) -> Data:
  match in:
    case True{}:
      Row(ds, x, v)
    case False{}:
      Den(ds, x, Sp.Val.of(v))

def con.row(ma: Maybe<&2, Fl.Val>, mb: Maybe<&2, Fl.Val>, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +x: Fl.Val, +ea: {Fc.Term.const(a, False{}) == ma : Maybe<&2, Fl.Val>}, +eb: {Fc.Term.const(b, True{}) == mb : Maybe<&2, Fl.Val>},
  h: {Fc.Fields.con(ma, mb) == Some{x} : Maybe<&2, Fl.Val>}, ha: @+y: Fl.Val -> {Fc.Term.const(a, False{}) == Some{y} : Maybe<&2, Fl.Val>} -> Den(ds, y, Sp.Val.of(a)), hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> Row(ds, y, b)) -> Row(ds, x, Te2.Tup.Q12(a, b)):
  match ma mb:
    case Some{+xa} Some{+xb}:
      %some.inj(Fl.Val.con{xa, xb}, x, h) : Row(ds, _, Te2.Tup.Q12(a, b))
      {\{Tuple: _ => ea2 => \{Tuple: +ys => (+t1: Cd.Val = Cd.Val.con{Sp.Val.of(a), ys}; \{Tuple: ey => \{Tuple: ty => ry => (+E = {D.Env{ds, Nil{}} : D.Env}; (t1, (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, xa), Some{Sp.Val.of(a)}, ea2) : {Cd.Atom.vals.con(_, D.Val.den(E, xb)) == Some{t1} : Maybe<&2, Cd.Val>}; (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, xb), Some{ys}, ey) : {Cd.Atom.vals.con(Some{Sp.Val.of(a)}, _) == Some{t1} : Maybe<&2, Cd.Val>}; {==} : {Cd.Atom.vals.con(Some{Sp.Val.of(a)}, D.Val.den(E, xb)) == Some{t1} : Maybe<&2, Cd.Val>}) : {D.Val.den(E, Fl.Val.con{xa, xb}) == Some{t1} : Maybe<&2, Cd.Val>}), (%Equal.sym(Bool, Ks.Val.is_term(Sp.Val.of(a)), True{}, {\{Bk.Term.Var: _ => {==}; \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @t2: Bk.Term -> K1.Yes(Ks.Val.is_term(Sp.Val.of(t2)))}(a)) : K1.Yes(Bool.and(_, Ks.Val.are_terms(ys))); ty : K1.Yes(Ks.Val.are_terms(t1))), Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), z}, Sp.Val.of(b), D.K.row(ys), ry))); \{}}; \{}}); \{}}; \{}} : @+da2: Den(ds, xa, Sp.Val.of(a)) -> @+rb2: Row(ds, xb, b) -> Row(ds, Fl.Val.con{xa, xb}, Te2.Tup.Q12(a, b))}(ha(xa, ea), hb(xb, eb))
    case Some{_} None{}:
      some.no(Row(ds, x, Te2.Tup.Q12(a, b)), x, h)
    case None{} _:
      some.no(Row(ds, x, Te2.Tup.Q12(a, b)), x, h)

# a value without a cell means the same as a constant and as a value
def flat.den(p: Fl.Val, +ds: List<&2, Bk.Def>, +x: Fl.Val, +y: Cd.Val, h: {Fc.Val.flat(p) == Some{x} : Maybe<&2, Fl.Val>}, d: {D.Val.den(D.Env{ds, Nil{}}, p) == Some{y} : Maybe<&2, Cd.Val>}) -> Den(ds, x, y):
  match p:
    case Fl.Val.lab{_}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.rfl{}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.opq{}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.tup{_, _, _}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      +dd = d
      %some.inj(p, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.nat{+n}:
      +dd = d
      %some.inj(p, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.u32{+n}:
      +dd = d
      %some.inj(p, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.word{+n, +w}:
      +dd = d
      %some.inj(p, x, h) : Den(ds, _, y)
      (dd, dd)
    case Fl.Val.odd{_}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.fun{_, _}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.exp{_, _}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.nil{}:
      some.no(Den(ds, x, y), x, h)
    case Fl.Val.con{_, _}:
      some.no(Den(ds, x, y), x, h)

# the constant x of the term v
def den(v: Bk.Term, in: Bool, +ds: List<&2, Bk.Def>, +x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> Dn(in, ds, x, v):
  match v in:
    case Bk.Term.Lab{+k} True{}:
      By.bool.of(Te3.is_eq.unit(k), b2 => @h2: {Fc.Fields.end(b2) == Some{x} : Maybe<&2, Fl.Val>} -> Row(ds, x, Bk.Term.Lab{k}), +e2 => h2 => (%some.inj(Fl.Val.nil{}, x, h2) : Row(ds, _, Bk.Term.Lab{k}); (Cd.Val.nil{}, {==}, {==}, (%Np.name.eq(k, Pg.Program.name.unit(), e2) : {Cd.Val.lab{k} == Cd.Val.lab{_} : Cd.Val}; {==}))), e2 => h2 => some.no(Row(ds, x, Bk.Term.Lab{k}), x, h2))(h)
    case Bk.Term.Lab{+k} False{}:
      %some.inj(Fl.Val.lab{k}, x, h) : Den(ds, _, Cd.Val.lab{k})
      ({==}, {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b} True{}:
      con.row(Fc.Term.const(a, False{}), Fc.Term.const(b, in), ds, a, b, x, {==}, {==}, h, y => e => den(a, False{}, ds, y, e), y => e => den(b, in, ds, y, e))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{+t0}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{+t0}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{+t0, +t1}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{+t0}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{+t0, +t1}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{+t0, +t1}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{+t0}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{+t0}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +b} False{}:
      -t3 = Den(ds, x, Sp.Val.of(Te2.Tup.Q1(k, b)))
      By.maybe.of(Fl.Val, Fc.Term.const(b, True{}), m => @h3: {Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == Some{x} : Maybe<&2, Fl.Val>} -> t3, +e3 => h3 => some.no(t3, x, h3), +vs => e3 => h3 => {\{Tuple: +ys => \{Tuple: ey => \{Tuple: ty => ry => (%Equal.sym(Cd.Val, Sp.Val.of(b), D.K.row(ys), ry) : Den(ds, x, Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, _}); flat.den(Fl.Val.pack(k, vs), ds, x, D.K.ctor(k, ys), h3, Vs.val.pack(D.Env{ds, Nil{}}, k, vs, ys, ey, ty))); \{}}; \{}}; \{}} : @+r2: Row(ds, vs, b) -> t3}(den(b, True{}, ds, vs, e3)))(h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{+t0, +t1, +t2}, +b} False{}:
      some.no(Den(ds, x, Sp.Val.of(v)), x, h)
    case Bk.Term.Var{+t0} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Ref{+t0} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Ann{+t0, +t1} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Let{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Typ{+t0} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Min{+t0, +t1} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.All{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Lam{+t0, +t1} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.App{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Sig{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Prj{+t0} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Enu{+t0} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Mat{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Efq{} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Eql{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Rfl{} +i0:
      some.no(Dn(i0, ds, x, v), x, h)
    case Bk.Term.Rwt{+t0, +t1, +t2} +i0:
      some.no(Dn(i0, ds, x, v), x, h)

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

def no.Yes(-v: Bk.Term, -x: Fl.Val, h: {None{} == Some{x} : Maybe<&2, Fl.Val>}) -> K1.Yes(is_const(v)):
  some.no(K1.Yes(is_const(v)), x, h)


def tup.raw(a: Nv.Out, b: Nv.Out, +x: Cd.Val, +y: Cd.Val, ea: {Nv.Code.const(N.rw(a)) == Some{x} : Maybe<&2, Cd.Val>}, eb: {Nv.Code.const(N.rw(b)) == Some{y} : Maybe<&2, Cd.Val>}) ->
  {Nv.Tup.out(Bk.Quan.Q1{}, a, b) == Nv.Out.value(Nil{}, Cd.Code.lit{Te4.tup.Q1(x, y)}) : Nv.Out}:
  match a b:
    case Nv.Out{+sa, +ca, +ra, _, _} Nv.Out{+sb, +cb, +rb, _, _}:
      -t1 = Nv.Out.value(Nil{}, Cd.Code.lit{Te4.tup.Q1(x, y)})
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Code.const(ra), Some{x}, ea) : {Nv.Tup.out.of(Nv.Tup.const(Bk.Quan.Q1{}, _, Nv.Code.const(rb)), Bk.Quan.Q1{}, sa, ca, ra, sb, cb, rb) == t1 : Nv.Out}
      %Equal.sym(Maybe<&2, Cd.Val>, Nv.Code.const(rb), Some{y}, eb) : {Nv.Tup.out.of(Nv.Tup.const(Bk.Quan.Q1{}, Some{x}, _), Bk.Quan.Q1{}, sa, ca, ra, sb, cb, rb) == t1 : Nv.Out}
      {==}

# the raw code of v is the constant that v is
def raw(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +tn: List<&2, Bool>, +h: K1.Yes(is_const(v))) -> {const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      +oa = Te.out.of2(sg, a, tn)
      +ob = Te.out.of2(sg, b, tn)
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)}}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, sg, tn, K1.and.l(is_const(a), is_const(b), h)), raw(b, sg, tn, K1.and.r(is_const(a), is_const(b), h)))) :
        {Nv.Code.const(N.rw(_)) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Var{_}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Ref{_}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Ann{_, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Let{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Typ{_}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Min{_, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.All{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Lam{_, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.App{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Sig{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Prj{_}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Enu{_}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Mat{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Efq{}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Eql{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Rfl{}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)
    case Bk.Term.Rwt{_, _, _}:
      K1.ff({const.rw(sg, v, tn) == Some{Sp.Val.of(v)} : Maybe<&2, Cd.Val>}, h)

# K's code of a def that is a constant gives the value of its body
def run(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +kd: List<&2, Cd.Def>, +h: K1.Yes(is_const(v))) -> Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>:
  match v:
    case Bk.Term.Lab{_}:
      (3n, {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      +t5 = P.en1(Cd.Val.nil{})
      +oa = Nv.Term.out(sg, a, Nil{}, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, Nil{}, None{}, None{}, Nil{})
      +x = {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      -t4: Cd.Step = Cd.Step.done{x}
      +t3 = N.St(Cd.Code.lit{x}, t5, Nil{})
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{x}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, sg, Nil{}, K1.and.l(is_const(a), is_const(b), h)), raw(b, sg, Nil{}, K1.and.r(is_const(a), is_const(b), h)))) :
        Sigma<&2, &2, Nat, n => {Cd.State.run(n, kd, N.St(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, _))}, t5, Nil{})) == t4 : Cd.Step}>
      {\{Tuple: n2 => e2 => (2n+n2, e2); \{}} : @h3: Sigma<&2, &2, Nat, n4 => {Cd.State.run(n4, kd, t3) == t4 : Cd.Step}> -> Sigma<&2, &2, Nat, n4 => {Cd.State.run(n4, kd, N.St(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.cut{[Nv.Atom.e()], Cd.Code.lit{x}}}, t5, Nil{})) == t4 : Cd.Step}>}({\{Tuple: w => \{Tuple: \{Tuple: +j => e => _ => (1n+j, K.run.of(1n+j, kd, t3, t4, w, e)); \{}}; \{}}; \{}} : @h2: Pk.KB(kd, t3, t4, Nat.add(Nat.mul(5n, Co.dsz(x)), Nat.mul(2n, Sp.Frames.words(Nil{})))) -> Sigma<&2, &2, Nat, n3 => {Cd.State.run(n3, kd, t3) == t4 : Cd.Step}>}(Co.lit.k(x, kd, t5, Nil{})))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Var{+t0}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Ref{+t0}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Ann{+t0, +t1}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Let{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Typ{+t0}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Min{+t0, +t1}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.All{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Lam{+t0, +t1}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.App{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Sig{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Prj{+t0}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Enu{+t0}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Mat{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Efq{}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Eql{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Rfl{}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)
    case Bk.Term.Rwt{+t0, +t1, +t2}:
      K1.ff(Sigma<&2, &2, Nat, n => {run.St(n, kd, sg, k, v) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}>, h)

# What Build says
# ---------------

def con.is(ma: Maybe<&2, Fl.Val>, mb: Maybe<&2, Fl.Val>, +a: Bk.Term, +b: Bk.Term, -x: Fl.Val, +ea: {Fc.Term.const(a, False{}) == ma : Maybe<&2, Fl.Val>}, +eb: {Fc.Term.const(b, True{}) == mb : Maybe<&2, Fl.Val>}, h: {Fc.Fields.con(ma, mb) == Some{x} : Maybe<&2, Fl.Val>},
  ha: @+y: Fl.Val -> {Fc.Term.const(a, False{}) == Some{y} : Maybe<&2, Fl.Val>} -> K1.Yes(is_const(a)), hb: @+y: Fl.Val -> {Fc.Term.const(b, True{}) == Some{y} : Maybe<&2, Fl.Val>} -> K1.Yes(is_const(b))) -> K1.Yes(is_const(a) && is_const(b)):
  match ma mb:
    case Some{+xa} Some{+xb}:
      K1.and.i(is_const(a), is_const(b), ha(xa, ea), hb(xb, eb))
    case Some{_} None{}:
      some.no(K1.Yes(is_const(a) && is_const(b)), x, h)
    case None{} _:
      some.no(K1.Yes(is_const(a) && is_const(b)), x, h)

def const.is(v: Bk.Term, in: Bool, -x: Fl.Val, h: {Fc.Term.const(v, in) == Some{x} : Maybe<&2, Fl.Val>}) -> K1.Yes(is_const(v)):
  match v in:
    case Bk.Term.Lab{_} _:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b} True{}:
      con.is(Fc.Term.const(a, False{}), Fc.Term.const(b, in), a, b, x, {==}, {==}, h, y => e => const.is(a, False{}, y, e), y => e => const.is(b, in, y, e))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b} _:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b} _:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Var{+t0}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ref{+t0}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Ann{+t0, +t1}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Let{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Typ{+t0}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Min{+t0, +t1}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.All{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lam{+t0, +t1}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.App{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Sig{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Tup{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Prj{+t0}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Enu{+t0}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, +b} False{}:
      By.maybe.of(Fl.Val, Fc.Term.const(b, True{}), m => @h2: {Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == Some{x} : Maybe<&2, Fl.Val>} -> K1.Yes(is_const(b)), +e2 => h2 => no.Yes(b, x, h2), vs => e2 => h2 => const.is(b, True{}, vs, e2))(h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Mat{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Efq{}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Eql{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rfl{}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Rwt{+t0, +t1, +t2}, +b} False{}:
      no.Yes(v, x, h)
    case Bk.Term.Var{+t0} _:
      no.Yes(v, x, h)
    case Bk.Term.Ref{+t0} _:
      no.Yes(v, x, h)
    case Bk.Term.Ann{+t0, +t1} _:
      no.Yes(v, x, h)
    case Bk.Term.Let{+t0, +t1, +t2} _:
      no.Yes(v, x, h)
    case Bk.Term.Typ{+t0} _:
      no.Yes(v, x, h)
    case Bk.Term.Min{+t0, +t1} _:
      no.Yes(v, x, h)
    case Bk.Term.All{+t0, +t1, +t2} _:
      no.Yes(v, x, h)
    case Bk.Term.Lam{+t0, +t1} _:
      no.Yes(v, x, h)
    case Bk.Term.App{+t0, +t1, +t2} _:
      no.Yes(v, x, h)
    case Bk.Term.Sig{+t0, +t1, +t2} _:
      no.Yes(v, x, h)
    case Bk.Term.Prj{+t0} _:
      no.Yes(v, x, h)
    case Bk.Term.Enu{+t0} _:
      no.Yes(v, x, h)
    case Bk.Term.Mat{+t0, +t1, +t2} _:
      no.Yes(v, x, h)
    case Bk.Term.Efq{} _:
      no.Yes(v, x, h)
    case Bk.Term.Eql{+t0, +t1, +t2} _:
      no.Yes(v, x, h)
    case Bk.Term.Rfl{} _:
      no.Yes(v, x, h)
    case Bk.Term.Rwt{+t0, +t1, +t2} _:
      no.Yes(v, x, h)

# a constant is no function
def const.runs(v: Bk.Term, h: K1.Yes(is_const(v))) -> K1.No(Nv.Term.is_fun(v)):
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Var{_}:
      ff.No(v, h)
    case Bk.Term.Ref{_}:
      ff.No(v, h)
    case Bk.Term.Ann{_, _}:
      ff.No(v, h)
    case Bk.Term.Let{_, _, _}:
      ff.No(v, h)
    case Bk.Term.Typ{_}:
      ff.No(v, h)
    case Bk.Term.Min{_, _}:
      ff.No(v, h)
    case Bk.Term.All{_, _, _}:
      ff.No(v, h)
    case Bk.Term.Lam{_, _}:
      ff.No(v, h)
    case Bk.Term.App{_, _, _}:
      ff.No(v, h)
    case Bk.Term.Sig{_, _, _}:
      ff.No(v, h)
    case Bk.Term.Prj{_}:
      ff.No(v, h)
    case Bk.Term.Enu{_}:
      ff.No(v, h)
    case Bk.Term.Mat{_, _, _}:
      ff.No(v, h)
    case Bk.Term.Efq{}:
      ff.No(v, h)
    case Bk.Term.Eql{_, _, _}:
      ff.No(v, h)
    case Bk.Term.Rfl{}:
      ff.No(v, h)
    case Bk.Term.Rwt{_, _, _}:
      ff.No(v, h)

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

def body.val(m: Maybe<&2, Fl.Val>, b: Bool, +copy: Bool, r: Unit -> Bool, +c: Cd.Def, +x: Fl.Val, h: {Fc.Body.const(m, u => Fc.Body.pick(b, copy, r, y => c)) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}) -> {m == Some{x} : Maybe<&2, Fl.Val>}:
  match m b:
    case Some{+y} _:
      %h : {Some{val.of(Some{Fc.Body.val{y}}, y)} == Some{val.of(_, y)} : Maybe<&2, Fl.Val>}
      {==}
    case None{} True{}:
      match copy:
        case True{}:
          K1.ff({m == Some{x} : Maybe<&2, Fl.Val>}, (%h : {val.is(Some{Fc.Body{1n+Fc.Body.limit(), c}}) == val.is(_) : Bool}; {==}))
        case False{}:
          By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.limit()), ok2 => @h2: {Fc.Body.fit(ok2, Fc.Def.size(c), c) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>} -> {m == Some{x} : Maybe<&2, Fl.Val>}, h2 => K1.ff({m == Some{x} : Maybe<&2, Fl.Val>}, (%h2 : {val.is(Some{Fc.Body{Fc.Def.size(c), c}}) == val.is(_) : Bool}; {==})), h2 => K1.ff({m == Some{x} : Maybe<&2, Fl.Val>}, (%h2 : {val.is(None{}) == val.is(_) : Bool}; {==})))(h)
    case None{} False{}:
      +q = r(Unit{})
      K1.ff({m == Some{x} : Maybe<&2, Fl.Val>}, (%By.bool(q, r2 => K1.No(val.is(Fc.Body.rec.if(r2, y2 => c))), By.bool(Nat.is_le(Fc.Def.size(c), Fc.Body.rec.limit()), ok => K1.No(val.is(Fc.Body.rec.fit(ok, Fc.Def.size(c), c))), {==}, {==}), {==}) : {_ == True{} : Bool}; %h : {val.is(Fc.Body.rec.if(q, y => c)) == val.is(_) : Bool}; {==}))

def val.whole(v: Bk.Term, +hc: K1.Yes(is_const(v))) -> {Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Cd.Val, Cd.Val.whole(Sp.Val.of(a)), Sp.Val.of(a), val.whole(a, K1.and.l(is_const(a), is_const(b), hc))) : {Cd.Val.tup{Bk.Quan.Q1{}, _, Cd.Val.whole(Sp.Val.of(b))} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Cd.Val, Cd.Val.whole(Sp.Val.of(b)), Sp.Val.of(b), val.whole(b, K1.and.r(is_const(a), is_const(b), hc))) : {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), _} == Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      {==}
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Var{_}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Ref{_}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Ann{_, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Let{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Typ{_}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Min{_, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.All{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Lam{_, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.App{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Sig{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Prj{_}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Enu{_}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Mat{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Efq{}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Eql{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Rfl{}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)
    case Bk.Term.Rwt{_, _, _}:
      K1.ff({Cd.Val.whole(Sp.Val.of(v)) == Sp.Val.of(v) : Cd.Val}, hc)

def rcode.whole(v: Bk.Term, +sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +hc: K1.Yes(is_const(v))) -> {Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}:
  match v:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      +oa = Nv.Term.out(sg, a, Nil{}, None{}, None{}, Nil{})
      +ob = Nv.Term.out(sg, b, Nil{}, None{}, None{}, Nil{})
      +x = {Cd.Val.tup{Bk.Quan.Q1{}, Sp.Val.of(a), Sp.Val.of(b)} : Cd.Val}
      %Equal.sym(Nv.Out, Nv.Tup.out(Bk.Quan.Q1{}, oa, ob), Nv.Out.value(Nil{}, Cd.Code.lit{x}), tup.raw(oa, ob, Sp.Val.of(a), Sp.Val.of(b), raw(a, sg, Nil{}, K1.and.l(is_const(a), is_const(b), hc)), raw(b, sg, Nil{}, K1.and.r(is_const(a), is_const(b), hc)))) :
        {Cd.Code.whole(Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, _))}) == Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Nv.Out.code(Nv.Out.leaf(Nil{}, Some{k}, _))} : Cd.Code}
      Equal.cong(Cd.Val, Cd.Code, z => Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Cd.Code.cut{[Nv.Atom.e()], Cd.Code.lit{z}}}, Cd.Val.whole(x), x, val.whole(v, hc))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Var{_}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Ref{_}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Ann{_, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Let{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Typ{_}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Min{_, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.All{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Lam{_, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.App{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Sig{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Prj{_}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Enu{_}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Mat{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Efq{}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Eql{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Rfl{}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)
    case Bk.Term.Rwt{_, _, _}:
      K1.ff({Cd.Code.whole(Sg.rcode(sg, k, v)) == Sg.rcode(sg, k, v) : Cd.Code}, hc)

# Build says that the def k is the constant x: it stands for a value y, which K's code of the
# def gives to any frames
def Const(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +x: Fl.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, y => K1.P2(Den(ds, x, y), O.Gets(Bw.Book.made(ds), Cd.Step.jump(Bw.find.made2(ds, k), kf), y, kf))>

def const.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +v: Bk.Term, +x: Fl.Val, +kf: List<&2, Cd.Frame>, +b: {Gh.bod(El.Book.get(ds, k)) == Some{v} : Maybe<Bk.Term>}, +h: {Fc.Term.const(v, False{}) == Some{x} : Maybe<&2, Fl.Val>}) -> Const(ds, k, x, kf):
  +t2 = Bw.Book.made(ds)
  -t1 = Bw.Maybe.with(Bw.Book.found(ds), Te5.find.code(ds, k))
  +hc = {const.is(v, False{}, x, h) : K1.Yes(is_const(v))}
  (Sp.Val.of(v), den(v, False{}, ds, x, h), {\{Tuple: n => e => (+c = Sg.rcode(Nv.Sigs.of(ds), k, v); +f = Equal.trans(Maybe<&2, Cd.Def>, Bw.find.made2(ds, k), t1, Some{Cd.Def.run{k, c}}, Bw.find.made(ds, k), (%By.bool(Bw.Book.found(ds), fd => {Bw.Def.with(fd, Cd.Def.run{k, c}) == Cd.Def.run{k, c} : Cd.Def}, (%rcode.whole(v, Nv.Sigs.of(ds), k, hc) : {Cd.Def.run{k, Cd.Code.whole(c)} == Cd.Def.run{k, _} : Cd.Def}; {==}), {==}) : {t1 == Some{_} : Maybe<&2, Cd.Def>}; %Sg.find.run(ds, k, v, b, const.runs(v, hc)) : {t1 == Bw.Maybe.with(Bw.Book.found(ds), _) : Maybe<&2, Cd.Def>}; {==})); %Equal.sym(Maybe<&2, Cd.Def>, Bw.find.made2(ds, k), Some{Cd.Def.run{k, c}}, f) : O.Gets(t2, Cd.Step.jump(_, kf), Sp.Val.of(v), kf); O.gets.on(n, t2, Cd.State{c, P.en1(Cd.Val.nil{}), Nil{}}, Sp.Val.of(v), kf, e)); \{}} : @h2: Sigma<&2, &2, Nat, n2 => {Cd.State.run(n2, t2, N.St(Sg.rcode(Nv.Sigs.of(ds), k, v), P.en1(Cd.Val.nil{}), Nil{})) == Cd.Step.done{Sp.Val.of(v)} : Cd.Step}> -> O.Gets(t2, Cd.Step.jump(Bw.find.made2(ds, k), kf), Sp.Val.of(v), kf)}(run(v, Nv.Sigs.of(ds), k, t2, hc)))

# FACT 1b: the constants
def const(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -i: Fc.Info, +h: {D.Info.of(ds, k) == Some{i} : Maybe<&2, Fc.Info>}, +x: Fl.Val, +b: {Is.Info.body(i) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}, +kf: List<&2, Cd.Frame>) -> Const(ds, k, x, kf):
  {\{Df.Found.none: _ => e => Df.info.no(Const(ds, k, x, kf), i, (%e : {_ == Some{i} : Maybe<&2, Fc.Info>}; h)); \{Df.Found.def: +v => bv => _ => e => (+j = Df.info(ds, k, v); +ij = {Df.info.inj(j, i, (%e : {_ == Some{i} : Maybe<&2, Fc.Info>}; h)) : {j == i : Fc.Info}}; const.of(ds, k, v, x, kf, bv, body.val(Fc.Term.const(v, False{}), Bool.or(Fc.Copy.is(k), Nat.is_lt(0n, Fc.Term.left(v, k, Fc.Term.limit()))), Fc.Copy.is(k), Df.Rec(v, k), Df.code(ds, k, v), x, (%Equal.sym(Fc.Info, j, i, ij) : {Is.Info.body(_) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>}; b : {Is.Info.body(j) == Some{Fc.Body.val{x}} : Maybe<&2, Fc.Body>})))); \{}}} : @f2: Df.Found<ds, k> -> Const(ds, k, x, kf)}(Df.found(ds, k))
