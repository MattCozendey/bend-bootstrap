# flat: lists of values, and the lists of K that they are
# =======================================================
#
# K has the arguments of a call in one list, each one after its label. The blocks that get
# them alone make this list again, from its end.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Rk
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/call_take.bend as Ta
import ../../Drive/proofs/made_vals.bend as Mv
import ../impl.bend as Fa
import ./special_join.bend as J
# the laws of other packages that the proofs use are filled in these files
import ../../Drive/proofs/val_den.bend as Vd

# Lists of K
# ----------

def terms.append(xs: Cd.Val, +ts: Cd.Val, +h: R.True(Ks.Val.are_terms(xs)), +g: R.True(Ks.Val.are_terms(ts))) -> R.True(Ks.Val.are_terms(Cd.Val.append(xs, ts))):
  match xs:
    case Cd.Val.con{+a, +b}:
      K.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.append(b, ts)), K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), terms.append(b, ts, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), g))
    case Cd.Val.nil{}:
      g
    case Cd.Val.lab{+r0}:
      g
    case Cd.Val.rfl{}:
      g
    case Cd.Val.opq{}:
      g
    case Cd.Val.tup{+r0, +r1, +r2}:
      g
    case Cd.Val.fun{+r0, +r1, +r2}:
      g
    case Cd.Val.exp{+r0, +r1}:
      g
    case Cd.Val.pap{+r0, +r1, +r2}:
      g

# a list with a value is a list
def long.terms(xs: Cd.Val, h: R.True(D.Val.is_long(1n, xs))) -> R.True(Ks.Val.are_terms(xs)):
  match xs:
    case Cd.Val.con{_, _}:
      h
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+r0}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.tup{+r0, +r1, +r2}:
      h
    case Cd.Val.fun{+r0, +r1, +r2}:
      h
    case Cd.Val.exp{+r0, +r1}:
      h
    case Cd.Val.pap{+r0, +r1, +r2}:
      h

def long.append(xs: Cd.Val, +ts: Cd.Val, +h: R.True(D.Val.is_long(1n, xs)), +g: R.True(Ks.Val.are_terms(ts))) -> R.True(D.Val.is_long(1n, Cd.Val.append(xs, ts))):
  match xs:
    case Cd.Val.con{+a, +b}:
      K.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.append(b, ts)), K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), terms.append(b, ts, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), g))
    case Cd.Val.nil{}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.lab{+r0}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.rfl{}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.opq{}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.tup{+r0, +r1, +r2}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.fun{+r0, +r1, +r2}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.exp{+r0, +r1}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)
    case Cd.Val.pap{+r0, +r1, +r2}:
      K.ff(R.True(D.Val.is_long(1n, ts)), h)

# a list with a value more at its end has a value
def long.snoc(zs: Cd.Val, -y: Cd.Val, h: R.True(Ks.Val.are_terms(Cd.Val.snoc(zs, y)))) -> R.True(D.Val.is_long(1n, Cd.Val.snoc(zs, y))):
  match zs:
    case Cd.Val.con{_, _}:
      h
    case Cd.Val.nil{}:
      h
    case Cd.Val.lab{+r0}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.tup{+r0, +r1, +r2}:
      h
    case Cd.Val.fun{+r0, +r1, +r2}:
      h
    case Cd.Val.exp{+r0, +r1}:
      h
    case Cd.Val.pap{+r0, +r1, +r2}:
      h

def terms.proper(xs: Cd.Val, +h: R.True(Ks.Val.are_terms(xs))) -> R.True(Ta.proper(xs)):
  match xs:
    case Cd.Val.con{+a, +b}:
      terms.proper(b, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+r0}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.tup{+r0, +r1, +r2}:
      h
    case Cd.Val.fun{+r0, +r1, +r2}:
      h
    case Cd.Val.exp{+r0, +r1}:
      h
    case Cd.Val.pap{+r0, +r1, +r2}:
      h

def terms.zip(ds: List<&2, Bool>, ys: Cd.Val, +h: R.True(Ks.Val.are_terms(ys))) -> R.True(Ks.Val.are_terms(Ta.zip(ds, ys))):
  match ds ys:
    case Nil{} _:
      {==}
    case Con{+d, +r} Cd.Val.con{+y, +zs}:
      K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(Ta.zip(r, zs)), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h), terms.zip(r, zs, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h)))
    case Con{+d, +r} Cd.Val.nil{}:
      {==}
    case Con{+d, +r} Cd.Val.lab{+r0}:
      {==}
    case Con{+d, +r} Cd.Val.rfl{}:
      {==}
    case Con{+d, +r} Cd.Val.opq{}:
      {==}
    case Con{+d, +r} Cd.Val.tup{+r0, +r1, +r2}:
      {==}
    case Con{+d, +r} Cd.Val.fun{+r0, +r1, +r2}:
      {==}
    case Con{+d, +r} Cd.Val.exp{+r0, +r1}:
      {==}
    case Con{+d, +r} Cd.Val.pap{+r0, +r1, +r2}:
      {==}

def long.con(ys: Cd.Val, -d: Bool, +r: List<&2, Bool>, +h: R.True(D.Val.is_long(1n, ys))) -> R.True(D.Val.is_long(1n, Ta.zip(Con{d, r}, ys))):
  match ys:
    case Cd.Val.con{+y, +zs}:
      K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(Ta.zip(r, zs)), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h), terms.zip(r, zs, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h)))
    case Cd.Val.nil{}:
      h
    case Cd.Val.lab{+r0}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.tup{+r0, +r1, +r2}:
      h
    case Cd.Val.fun{+r0, +r1, +r2}:
      h
    case Cd.Val.exp{+r0, +r1}:
      h
    case Cd.Val.pap{+r0, +r1, +r2}:
      h

# the list of all arguments has a value, if there is one argument
def long.zip(ds: List<&2, Bool>, -m: Nat, +ys: Cd.Val, l: {List.length(&2, Bool, ds) == 1n+m : Nat}, h: R.True(D.Val.is_long(1n, ys))) -> R.True(D.Val.is_long(1n, Ta.zip(ds, ys))):
  match ds:
    case Nil{}:
      Mv.zero.no(R.True(D.Val.is_long(1n, Ta.zip(Nil{}, ys))), m, l)
    case Con{+d, +r}:
      long.con(ys, d, r, h)

# Lists of Flow
# -------------

def list.of(a: Fl.Val, +E: D.Env, +xs: Cd.Val, +da: R.Is(D.Val.den(E, a), xs), +ta: R.True(Ks.Val.are_terms(xs))) -> R.True(J.is_list(a)):
  match a:
    case Fl.Val.con{+v, +b}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, b), z => @+ta: R.True(Ks.Val.are_terms(z)) -> R.True(J.is_list(Fl.Val.con{v, b})), xs, da, y => zs => i => j => ta =>
        K.and.i(Fl.Val.is_term(v), J.is_list(b), Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(E, v, y, i), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ta)), list.of(b, E, zs, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ta))))(ta)
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+r0}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.lab{r0})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.lab{r0}, xs, da)), ta)
    case Fl.Val.rfl{}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.rfl{})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.rfl{}, xs, da)), ta)
    case Fl.Val.opq{}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.opq{})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.opq{}, xs, da)), ta)
    case Fl.Val.tup{+r0, +r1, +r2}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.tup{r0, r1, r2})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.tup{r0, r1, r2}, xs, da)), ta)
    case Fl.Val.ctor{+r0, +r1}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.ctor{r0, r1})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.ctor{r0, r1}, xs, da)), ta)
    case Fl.Val.nat{+r0}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.nat{r0})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.nat{r0}, xs, da)), ta)
    case Fl.Val.u32{+r0}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.u32{r0})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.u32{r0}, xs, da)), ta)
    case Fl.Val.word{+r0, +r1}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.word{r0, r1})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.word{r0, r1}, xs, da)), ta)
    case Fl.Val.odd{+r0}:
      Sy.no.use(R.True(J.is_list(Fl.Val.odd{r0})), xs, da)
    case Fl.Val.fun{+r0, +r1}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.fun{r0, r1})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.fun{r0, r1}, xs, da)), ta)
    case Fl.Val.exp{+r0, +r1}:
      Mv.term.list(xs, R.True(J.is_list(Fl.Val.exp{r0, r1})), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.exp{r0, r1}, xs, da)), ta)

def den.append(a: Fl.Val, +t: Fl.Val, +E: D.Env, +xs: Cd.Val, +ts: Cd.Val, +da: R.Is(D.Val.den(E, a), xs), +ta: R.True(Ks.Val.are_terms(xs)), +dt: R.Is(D.Val.den(E, t), ts)) -> R.Is(D.Val.den(E, Fl.Val.append(a, t)), Cd.Val.append(xs, ts)):
  match a:
    case Fl.Val.con{+v, +b}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, b), z => @+ta: R.True(Ks.Val.are_terms(z)) -> R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.con{v, b}, t)), Cd.Val.append(z, ts)), xs, da, y => zs => i => j => ta =>
        Sy.con.mk(D.Val.den(E, v), D.Val.den(E, Fl.Val.append(b, t)), y, Cd.Val.append(zs, ts), i, den.append(b, t, E, zs, ts, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ta), dt)))(ta)
    case Fl.Val.nil{}:
      %Ki.some.inj(Cd.Val, Cd.Val.nil{}, xs, da) : R.Is(D.Val.den(E, t), Cd.Val.append(_, ts))
      dt
    case Fl.Val.lab{+r0}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.lab{r0}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.lab{r0}, xs, da)), ta)
    case Fl.Val.rfl{}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.rfl{}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.rfl{}, xs, da)), ta)
    case Fl.Val.opq{}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.opq{}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.opq{}, xs, da)), ta)
    case Fl.Val.tup{+r0, +r1, +r2}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.tup{r0, r1, r2}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.tup{r0, r1, r2}, xs, da)), ta)
    case Fl.Val.ctor{+r0, +r1}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.ctor{r0, r1}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.ctor{r0, r1}, xs, da)), ta)
    case Fl.Val.nat{+r0}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.nat{r0}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.nat{r0}, xs, da)), ta)
    case Fl.Val.u32{+r0}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.u32{r0}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.u32{r0}, xs, da)), ta)
    case Fl.Val.word{+r0, +r1}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.word{r0, r1}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.word{r0, r1}, xs, da)), ta)
    case Fl.Val.odd{+r0}:
      Sy.no.use(R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.odd{r0}, t)), Cd.Val.append(xs, ts)), xs, da)
    case Fl.Val.fun{+r0, +r1}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.fun{r0, r1}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.fun{r0, r1}, xs, da)), ta)
    case Fl.Val.exp{+r0, +r1}:
      Mv.term.list(xs, R.Is(D.Val.den(E, Fl.Val.append(Fl.Val.exp{r0, r1}, t)), Cd.Val.append(xs, ts)), Equal.sym(Bool, True{}, Ks.Val.is_term(xs), V.val.term(E, Fl.Val.exp{r0, r1}, xs, da)), ta)

def append.nil(a: Fl.Val, +h: R.True(J.is_list(a))) -> {Fl.Val.append(a, Fl.Val.nil{}) == a : Fl.Val}:
  match a:
    case Fl.Val.con{+v, +b}:
      Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{v, z}, Fl.Val.append(b, Fl.Val.nil{}), b, append.nil(b, K.and.r(Fl.Val.is_term(v), J.is_list(b), h)))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.nil{} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.nil{} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.nil{} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.exp{r0, r1} : Fl.Val}, h)

def rev.two(+a: Fl.Val, h: R.True(J.is_list(a))) -> {J.rev(J.rev(a, Fl.Val.nil{}), Fl.Val.nil{}) == a : Fl.Val}:
  Equal.trans(Fl.Val, J.rev(J.rev(a, Fl.Val.nil{}), Fl.Val.nil{}), Fl.Val.append(a, Fl.Val.nil{}), a, J.rev.rev(a, Fl.Val.nil{}, Fl.Val.nil{}), append.nil(a, h))

# the arguments vs, each one after its label
def zip(ds: List<&2, Bool>, vs: Fl.Val) -> Fl.Val:
  match ds vs:
    case Con{d, r} Fl.Val.con{v, ws}:
      Fl.Val.con{Fl.Val.lab{Cd.Name.quan(d)}, Fl.Val.con{v, zip(r, ws)}}
    case _ _:
      Fl.Val.nil{}

def zip.den(ds: List<&2, Bool>, vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +dv: R.Is(D.Val.den(E, vs), ys), +ta: R.True(Ks.Val.are_terms(ys))) -> R.Is(D.Val.den(E, zip(ds, vs)), Ta.zip(ds, ys)):
  match ds vs:
    case Nil{} _:
      {==}
    case Con{+d, +r} Fl.Val.con{+v, +ws}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, ws), z => @+ta: R.True(Ks.Val.are_terms(z)) -> R.Is(D.Val.den(E, zip(Con{d, r}, Fl.Val.con{v, ws})), Ta.zip(Con{d, r}, z)), ys, dv, y => zs => i => j => ta =>
        Sy.con.mk(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(D.Val.den(E, v), D.Val.den(E, zip(r, ws))), Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{y, Ta.zip(r, zs)}, {==},
          Sy.con.mk(D.Val.den(E, v), D.Val.den(E, zip(r, ws)), y, Ta.zip(r, zs), i, zip.den(r, ws, E, zs, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ta)))))(ta)
    case Con{+d, +r} Fl.Val.nil{}:
      %Ki.some.inj(Cd.Val, Cd.Val.nil{}, ys, dv) : R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, _))
      {==}
    case Con{+d, +r} Fl.Val.lab{+r0}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.lab{r0}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.rfl{}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.rfl{}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.opq{}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.opq{}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.tup{+r0, +r1, +r2}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.tup{r0, r1, r2}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.ctor{+r0, +r1}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.ctor{r0, r1}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.nat{+r0}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.nat{r0}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.u32{+r0}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.u32{r0}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.word{+r0, +r1}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.word{r0, r1}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.odd{+r0}:
      Sy.no.use(R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), ys, dv)
    case Con{+d, +r} Fl.Val.fun{+r0, +r1}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.fun{r0, r1}, ys, dv)), ta)
    case Con{+d, +r} Fl.Val.exp{+r0, +r1}:
      Mv.term.list(ys, R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.exp{r0, r1}, ys, dv)), ta)
