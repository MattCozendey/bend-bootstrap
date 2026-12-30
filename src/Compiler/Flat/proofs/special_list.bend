# flat: lists of values, and the lists of K that they are
# =======================================================
#
# K has the arguments of a call in one list, each one after its label. The blocks that get
# them alone make this list again, from its end.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/view.bend as Cv
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/call_take.bend as Ta
import ../../Drive/proofs/made_vals.bend as Mv
import ./special_join.bend as J
# the laws of other packages that the proofs use are filled in these files
import ../../Drive/proofs/val_den.bend as Vd

# Lists of K
# ----------

def terms.append.Goal(t0: Cd.Val, u: Cd.Val) -> Type:
  @+h0: R.True(Ks.Val.are_terms(u)) -> @+g0: R.True(Ks.Val.are_terms(t0)) -> R.True(Ks.Val.are_terms(Cd.Val.append(u, t0)))

def terms.append.cons(+t0: Cd.Val, +a: Cd.Val, +b: Cd.Val, ih: terms.append.Goal(t0, b)) ->
  terms.append.Goal(t0, Cd.Val.con{a, b}):
  +h0 => +g0 => K.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.append(b, t0)), K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h0), ih(K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h0), g0))

def terms.append(xs: Cd.Val, +ts: Cd.Val, +h: R.True(Ks.Val.are_terms(xs)), +g: R.True(Ks.Val.are_terms(ts))) -> R.True(Ks.Val.are_terms(Cd.Val.append(xs, ts))):
  Cv.val.con.rec(~Cd.Val, ~Type,
    ~terms.append.Goal,
    ~(t0 => u => @+h0: R.True(Ks.Val.are_terms(u)) -> @+g0: R.True(Ks.Val.are_terms(t0)) -> R.True(Ks.Val.are_terms(t0))),
    ~(_ => _ => R => R),
    ~(+_ => +_ => +_ => +g0 => g0),
    ~terms.append.cons,
    ~(+_ => {==}), ts, xs)(h, g)

# a list with a value is a list
def long.terms(xs: Cd.Val, h: R.True(D.Val.is_long(1n, xs))) -> R.True(Ks.Val.are_terms(xs)):
  Cv.val.at.f2(7n, 8n, Type, xs,
    u => R.True(D.Val.is_long(1n, u)) -> R.True(Ks.Val.are_terms(u)),
    _ => R.True(False{}) -> R.True(False{}),
    _ => R => R,
    _ => h0 => h0, {==}, _ => {==}, _ => _ => h0 => h0)(h)

def long.append(xs: Cd.Val, +ts: Cd.Val, +h: R.True(D.Val.is_long(1n, xs)), +g: R.True(Ks.Val.are_terms(ts))) -> R.True(D.Val.is_long(1n, Cd.Val.append(xs, ts))):
  Cv.val.at.f(8n, Type, xs,
    u => @+h0: R.True(D.Val.is_long(1n, u)) -> R.True(D.Val.is_long(1n, Cd.Val.append(u, ts))),
    _ => @+h0: R.True(False{}) -> R.True(D.Val.is_long(1n, ts)),
    _ => R => R,
    _ => h0 => K.ff(R.True(D.Val.is_long(1n, ts)), h0), {==},
    +a => +b => +h0 => K.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.append(b, ts)), K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h0), terms.append(b, ts, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h0), g)))(h)

# a list with a value more at its end has a value
def long.snoc(zs: Cd.Val, -y: Cd.Val, h: R.True(Ks.Val.are_terms(Cd.Val.snoc(zs, y)))) -> R.True(D.Val.is_long(1n, Cd.Val.snoc(zs, y))):
  Cv.val.at.f(9n, Bool, zs, u => Ks.Val.are_terms(Cd.Val.snoc(u, y)), u => D.Val.is_long(1n, Cd.Val.snoc(u, y)),
    u => b => {b == True{} : Bool} -> R.True(D.Val.is_long(1n, Cd.Val.snoc(u, y))), _ => h0 => h0, {==}, Unit{})(h)

def terms.proper.Goal(ctx: Unit, u: Cd.Val) -> Type:
  @+h0: R.True(Ks.Val.are_terms(u)) -> R.True(Ta.proper(u))

def terms.proper.cons(+ctx: Unit, +a: Cd.Val, +b: Cd.Val, ih: terms.proper.Goal(ctx, b)) ->
  terms.proper.Goal(ctx, Cd.Val.con{a, b}):
  +h0 => ih(K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h0))

def terms.proper(xs: Cd.Val, +h: R.True(Ks.Val.are_terms(xs))) -> R.True(Ta.proper(xs)):
  Cv.val.con.rec(~Unit, ~Type,
    ~terms.proper.Goal,
    ~(_ => u => @+h0: R.True(Ks.Val.are_terms(u)) -> R.True(Ks.Val.are_terms(u))),
    ~(_ => _ => R => R),
    ~(+_ => +_ => +h0 => h0),
    ~terms.proper.cons,
    ~(+_ => {==}), Unit{}, xs)(h)

def terms.zip(ds: List<&2, Bool>, ys: Cd.Val, +h: R.True(Ks.Val.are_terms(ys))) -> R.True(Ks.Val.are_terms(Ta.zip(ds, ys))):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      Cv.val.at.f(8n, Type, ys,
        u => @+h0: R.True(Ks.Val.are_terms(u)) -> R.True(Ks.Val.are_terms(Ta.zip(Con{d, r}, u))),
        u => @+h0: R.True(Ks.Val.are_terms(u)) -> R.True(True{}),
        _ => R => R, _ => _ => {==}, {==},
        +y => +zs => +h0 => K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(Ta.zip(r, zs)), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h0), terms.zip(r, zs, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h0))))(h)

def long.con(ys: Cd.Val, -d: Bool, +r: List<&2, Bool>, +h: R.True(D.Val.is_long(1n, ys))) -> R.True(D.Val.is_long(1n, Ta.zip(Con{d, r}, ys))):
  Cv.val.at.f(8n, Type, ys,
    u => @+h0: R.True(D.Val.is_long(1n, u)) -> R.True(D.Val.is_long(1n, Ta.zip(Con{d, r}, u))),
    _ => @+h0: R.True(False{}) -> R.True(False{}),
    _ => R => R, _ => h0 => h0, {==},
    +y => +zs => +h0 => K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(Ta.zip(r, zs)), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h0), terms.zip(r, zs, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), h0))))(h)

# the list of all arguments has a value, if there is one argument
def long.zip(ds: List<&2, Bool>, -m: Nat, +ys: Cd.Val, l: {List.length(&2, Bool, ds) == 1n+m : Nat}, h: R.True(D.Val.is_long(1n, ys))) -> R.True(D.Val.is_long(1n, Ta.zip(ds, ys))):
  match ds:
    case Nil{}:
      Mv.zero.no(R.True(D.Val.is_long(1n, Ta.zip(Nil{}, ys))), m, l)
    case Con{+d, +r}:
      long.con(ys, d, r, h)

# Lists of Flow
# -------------

def val.nonterm.by(b: Bool, +a: Fl.Val, +E: D.Env, +xs: Cd.Val, +da: R.Is(D.Val.den(E, a), xs), +ta: R.True(Ks.Val.are_terms(xs)), e: {Fl.Val.is_term(a) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Mv.term.list(xs, {True{} == False{} : Bool}, Equal.sym(Bool, True{}, Ks.Val.is_term(xs), Equal.trans(Bool, True{}, Fl.Val.is_term(a), Ks.Val.is_term(xs), Equal.sym(Bool, Fl.Val.is_term(a), True{}, e), V.val.term(E, a, xs, da))), ta)

def val.nonterm(+a: Fl.Val, +E: D.Env, +xs: Cd.Val, +da: R.Is(D.Val.den(E, a), xs), +ta: R.True(Ks.Val.are_terms(xs))) -> {Fl.Val.is_term(a) == False{} : Bool}:
  val.nonterm.by(Fl.Val.is_term(a), a, E, xs, da, ta, {==})

def val.is_con(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

def list.of.Goal(ctx: Unit, u: Fl.Val, b: Bool) -> Type:
  {val.is_con(u) == b : Bool} -> @+E0: D.Env -> @+x0: Cd.Val -> @+d0: R.Is(D.Val.den(E0, u), x0) -> @+t0: R.True(Ks.Val.are_terms(x0)) -> R.True(J.is_list(u))

def list.of.cons(+ctx: Unit, +v: Fl.Val, +b: Fl.Val, ih: list.of.Goal(ctx, b, val.is_con(b))) ->
  list.of.Goal(ctx, Fl.Val.con{v, b}, val.is_con(Fl.Val.con{v, b})):
  _ => +E0 => +x0 => +d0 => +t0 =>
    Sy.con.use(D.Val.den(E0, v), D.Val.den(E0, b), z => @+t1: R.True(Ks.Val.are_terms(z)) -> R.True(J.is_list(Fl.Val.con{v, b})), x0, d0, y => zs => i => j => t1 =>
      K.and.i(Fl.Val.is_term(v), J.is_list(b), Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(E0, v, y, i), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t1)), ih({==}, E0, zs, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t1))))(t0)

def list.of.base(+ctx: Unit, +u: Fl.Val) -> list.of.Goal(ctx, u, False{}):
  hb => +E0 => +x0 => +d0 => +t0 =>
    Fv.val.nonterm.elim(u, w => {val.is_con(w) == False{} : Bool} -> R.Is(D.Val.den(E0, w), x0) -> R.True(J.is_list(w)), val.nonterm(u, E0, x0, d0, t0),
      +k => _ => d1 => Sy.no.use(R.True(J.is_list(Fl.Val.odd{k})), x0, d1),
      _ => _ => {==},
      +v => +b => h1 => _ => K.ft(R.True(J.is_list(Fl.Val.con{v, b})), h1))(hb, d0)

def list.of(a: Fl.Val, +E: D.Env, +xs: Cd.Val, +da: R.Is(D.Val.den(E, a), xs), +ta: R.True(Ks.Val.are_terms(xs))) -> R.True(J.is_list(a)):
  Fv.val.con.rec(~Unit, ~Bool, ~(_ => u => val.is_con(u)), ~(_ => _ => False{}),
    ~list.of.Goal,
    ~list.of.base,
    ~list.of.cons,
    ~(+_ => {==}), Unit{}, a)({==}, E, xs, da, ta)

def den.append.Goal(ctx: Unit, u: Fl.Val, b: Bool) -> Type:
  {val.is_con(u) == b : Bool} -> @+t0: Fl.Val -> @+E0: D.Env -> @+x0: Cd.Val -> @+ts0: Cd.Val -> @+d0: R.Is(D.Val.den(E0, u), x0) -> @+ta0: R.True(Ks.Val.are_terms(x0)) -> @+dt0: R.Is(D.Val.den(E0, t0), ts0) -> R.Is(D.Val.den(E0, Fl.Val.append(u, t0)), Cd.Val.append(x0, ts0))

def den.append.cons(+ctx: Unit, +v: Fl.Val, +b: Fl.Val, ih: den.append.Goal(ctx, b, val.is_con(b))) ->
  den.append.Goal(ctx, Fl.Val.con{v, b}, val.is_con(Fl.Val.con{v, b})):
  _ => +t0 => +E0 => +x0 => +ts0 => +d0 => +ta0 => +dt0 =>
    Sy.con.use(D.Val.den(E0, v), D.Val.den(E0, b), z => @+ta1: R.True(Ks.Val.are_terms(z)) -> R.Is(D.Val.den(E0, Fl.Val.append(Fl.Val.con{v, b}, t0)), Cd.Val.append(z, ts0)), x0, d0, y => zs => i => j => ta1 =>
      Sy.con.mk(D.Val.den(E0, v), D.Val.den(E0, Fl.Val.append(b, t0)), y, Cd.Val.append(zs, ts0), i, ih({==}, t0, E0, zs, ts0, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ta1), dt0)))(ta0)

def den.append.base(+ctx: Unit, +u: Fl.Val) -> den.append.Goal(ctx, u, False{}):
  hb => +t0 => +E0 => +x0 => +ts0 => +d0 => +ta0 => +dt0 =>
    Fv.val.nonterm.elim(u, w => {val.is_con(w) == False{} : Bool} -> R.Is(D.Val.den(E0, w), x0) -> R.Is(D.Val.den(E0, Fl.Val.append(w, t0)), Cd.Val.append(x0, ts0)), val.nonterm(u, E0, x0, d0, ta0),
      +k => _ => d1 => Sy.no.use(R.Is(D.Val.den(E0, Fl.Val.append(Fl.Val.odd{k}, t0)), Cd.Val.append(x0, ts0)), x0, d1),
      _ => d1 => (%Ki.some.inj(Cd.Val, Cd.Val.nil{}, x0, d1) : R.Is(D.Val.den(E0, t0), Cd.Val.append(_, ts0)); dt0),
      +v => +b => h1 => _ => K.ft(R.Is(D.Val.den(E0, Fl.Val.append(Fl.Val.con{v, b}, t0)), Cd.Val.append(x0, ts0)), h1))(hb, d0)

def den.append(a: Fl.Val, +t: Fl.Val, +E: D.Env, +xs: Cd.Val, +ts: Cd.Val, +da: R.Is(D.Val.den(E, a), xs), +ta: R.True(Ks.Val.are_terms(xs)), +dt: R.Is(D.Val.den(E, t), ts)) -> R.Is(D.Val.den(E, Fl.Val.append(a, t)), Cd.Val.append(xs, ts)):
  Fv.val.con.rec(~Unit, ~Bool, ~(_ => u => val.is_con(u)), ~(_ => _ => False{}),
    ~den.append.Goal,
    ~den.append.base,
    ~den.append.cons,
    ~(+_ => {==}), Unit{}, a)({==}, t, E, xs, ts, da, ta, dt)

def append.nil(a: Fl.Val, +h: R.True(J.is_list(a))) -> {Fl.Val.append(a, Fl.Val.nil{}) == a : Fl.Val}:
  Fv.val.list.rec(~Unit, ~(_ => u => J.is_list(u)), ~(_ => u => {Fl.Val.append(u, Fl.Val.nil{}) == u : Fl.Val}),
    ~(+_ => {==}), ~(+_ => +_ => {==}),
    ~(+_ => +v => +b => +h0 => ih => Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{v, z}, Fl.Val.append(b, Fl.Val.nil{}), b, ih(Unit{}, K.and.r(Fl.Val.is_term(v), J.is_list(b), h0)))),
    a, Unit{}, h)

def rev.two(+a: Fl.Val, h: R.True(J.is_list(a))) -> {J.rev(J.rev(a, Fl.Val.nil{}), Fl.Val.nil{}) == a : Fl.Val}:
  Equal.trans(Fl.Val, J.rev(J.rev(a, Fl.Val.nil{}), Fl.Val.nil{}), Fl.Val.append(a, Fl.Val.nil{}), a, J.rev.rev(a, Fl.Val.nil{}, Fl.Val.nil{}), append.nil(a, h))

# the arguments vs, each one after its label
def zip(ds: List<&2, Bool>, vs: Fl.Val) -> Fl.Val:
  match ds vs:
    case Con{d, r} Fl.Val.con{v, ws}:
      Fl.Val.con{Fl.Val.lab{Cd.Name.quan(d)}, Fl.Val.con{v, zip(r, ws)}}
    case _ _:
      Fl.Val.nil{}

def zip.den(ds: List<&2, Bool>, +vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +dv: R.Is(D.Val.den(E, vs), ys), +ta: R.True(Ks.Val.are_terms(ys))) -> R.Is(D.Val.den(E, zip(ds, vs)), Ta.zip(ds, ys)):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      Fv.val.nonterm.elim(vs, w => R.Is(D.Val.den(E, w), ys) -> R.Is(D.Val.den(E, zip(Con{d, r}, w)), Ta.zip(Con{d, r}, ys)), val.nonterm(vs, E, ys, dv, ta),
        +k => d1 => Sy.no.use(R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, ys)), ys, d1),
        d1 => (%Ki.some.inj(Cd.Val, Cd.Val.nil{}, ys, d1) : R.Is(Some{Cd.Val.nil{}}, Ta.zip(Con{d, r}, _)); {==}),
        +v => +ws => d1 =>
          Sy.con.use(D.Val.den(E, v), D.Val.den(E, ws), z => @+ta1: R.True(Ks.Val.are_terms(z)) -> R.Is(D.Val.den(E, zip(Con{d, r}, Fl.Val.con{v, ws})), Ta.zip(Con{d, r}, z)), ys, d1, y => zs => i => j => ta1 =>
            Sy.con.mk(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Cd.Atom.vals.con(D.Val.den(E, v), D.Val.den(E, zip(r, ws))), Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{y, Ta.zip(r, zs)}, {==},
              Sy.con.mk(D.Val.den(E, v), D.Val.den(E, zip(r, ws)), y, Ta.zip(r, zs), i, zip.den(r, ws, E, zs, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), ta1)))))(ta))(dv)
