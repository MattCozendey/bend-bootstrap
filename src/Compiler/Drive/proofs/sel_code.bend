# Drive, selects: the case of one of two constants
# ================================================
#
# The value of the case is the one or the other constant, and a test of two numbers says
# which. K goes the way of this constant to its end. So the value that K gives is the one
# of the two ends that the same test chooses.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./val_den.bend as Vd
import ./name_sort.bend as Ns
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_step.bend as Sp
import ./call_held.bend as He
import ./call_does.bend as Do
import ./call_ret.bend as Re
import ./test_spot.bend as Pl
import ./sel_arm.bend as Ar

# How the ends are stored
# -----------------------

# what the optimizer sees of an end that is stored as so
def Fits(so: Dr.Sort, l: Dr.Look) -> Data:
  match so:
    case Dr.Sort.num{u}:
      {Dr.Look.sort(l) == Dr.Sort.num{u} : Dr.Sort}
    case _:
      R.True(Dr.Look.is_unit(l))

def unit.fits(b: Bool, +l: Dr.Look, +m: Dr.Look, +so: Dr.Sort, e: {Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)) == b : Bool}, h: {Dr.Sel.sort(b, Dr.Sort.data{}) == Some{so} : Maybe<&2, Dr.Sort>}) -> R.P2(Fits(so, l), Fits(so, m)):
  match b:
    case True{}:
      +e2 = {e : R.True(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)))}
      (%Ki.some.inj(Dr.Sort, Dr.Sort.data{}, so, h) : R.P2(Fits(_, l), Fits(_, m)); (K.and.l(Dr.Look.is_unit(l), Dr.Look.is_unit(m), e2), K.and.r(Dr.Look.is_unit(l), Dr.Look.is_unit(m), e2)))
    case False{}:
      Ki.none.some(Dr.Sort, R.P2(Fits(so, l), Fits(so, m)), so, h)

def num.fits(b: Bool, +u: Nt.Num, +v: Nt.Num, +l: Dr.Look, +m: Dr.Look, +so: Dr.Sort, ea: {Dr.Look.sort(l) == Dr.Sort.num{u} : Dr.Sort}, eb: {Dr.Look.sort(m) == Dr.Sort.num{v} : Dr.Sort}, e: {Nt.Num.is_eq(u, v) == b : Bool},
  h: {Dr.Sel.sort(b, Dr.Sort.num{u}) == Some{so} : Maybe<&2, Dr.Sort>}) -> R.P2(Fits(so, l), Fits(so, m)):
  match b:
    case True{}:
      (%Ki.some.inj(Dr.Sort, Dr.Sort.num{u}, so, h) : R.P2(Fits(_, l), Fits(_, m)); (ea, (%Equal.sym(Nt.Num, u, v, Nu.num.eq(u, v, e)) : {Dr.Look.sort(m) == Dr.Sort.num{_} : Dr.Sort}; eb)))
    case False{}:
      Ki.none.some(Dr.Sort, R.P2(Fits(so, l), Fits(so, m)), so, h)

def sorts.fits(a: Dr.Sort, b: Dr.Sort, +l: Dr.Look, +m: Dr.Look, +so: Dr.Sort, ea: {Dr.Look.sort(l) == a : Dr.Sort}, eb: {Dr.Look.sort(m) == b : Dr.Sort}, h: {Dr.Sel.sorts(a, b, l, m) == Some{so} : Maybe<&2, Dr.Sort>}) -> R.P2(Fits(so, l), Fits(so, m)):
  match a b:
    case Dr.Sort.num{+u} Dr.Sort.num{+v}:
      num.fits(Nt.Num.is_eq(u, v), u, v, l, m, so, ea, eb, {==}, h)
    case Dr.Sort.num{_} Dr.Sort.any{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.num{_} Dr.Sort.data{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.num{_} Dr.Sort.free{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.any{} Dr.Sort.num{_}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.any{} Dr.Sort.any{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.any{} Dr.Sort.data{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.any{} Dr.Sort.free{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.data{} Dr.Sort.num{_}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.data{} Dr.Sort.any{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.data{} Dr.Sort.data{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.data{} Dr.Sort.free{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.free{} Dr.Sort.num{_}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.free{} Dr.Sort.any{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.free{} Dr.Sort.data{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)
    case Dr.Sort.free{} Dr.Sort.free{}:
      unit.fits(Bool.and(Dr.Look.is_unit(l), Dr.Look.is_unit(m)), l, m, so, {==}, h)

def is_num(so: Dr.Sort) -> Bool:
  match so:
    case Dr.Sort.num{_}:
      True{}
    case _:
      False{}

# such an end stands for a value
def any.no(-G: Type, -u: Nt.Num, e: {Dr.Sort.any{} == Dr.Sort.num{u} : Dr.Sort}) -> G:
  K.ff(G, Equal.cong(Dr.Sort, Bool, z => is_num(z), Dr.Sort.any{}, Dr.Sort.num{u}, e))

def num.den(m: Fl.Val, -kd: List<&2, Cd.Def>, -u: Nt.Num, e: {Dr.Val.sort(Fl.Val.number(m)) == Dr.Sort.num{u} : Dr.Sort}) -> Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>:
  match m:
    case Fl.Val.nat{+n}:
      (D.K.nat(n), {==})
    case Fl.Val.u32{+n}:
      (D.K.u32(n), {==})
    case Fl.Val.word{+n, +w}:
      (D.K.word(n, w), {==})
    case Fl.Val.lab{_}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.rfl{}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.opq{}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.tup{_, _, _}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.ctor{_, _}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.odd{_}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.fun{_, _}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.exp{_, _}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.nil{}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)
    case Fl.Val.con{_, _}:
      any.no(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, u, e)

def unit.den(m: Fl.Val, -kd: List<&2, Cd.Def>, e: R.True(Dr.Look.is_unit(Dr.Look.imm{m}))) -> Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>:
  match m:
    case Fl.Val.ctor{+k, Fl.Val.nil{}}:
      (D.K.ctor(k, Cd.Val.nil{}), {==})
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.lab{_}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.rfl{}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.opq{}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.tup{_, _, _}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.nat{_}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.u32{_}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.word{_, _}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.odd{_}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.fun{_, _}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.exp{_, _}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.nil{}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)
    case Fl.Val.con{_, _}:
      K.ff(Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>, e)

def imm.den(so: Dr.Sort, +m: Fl.Val, -kd: List<&2, Cd.Def>, h: Fits(so, Dr.Look.imm{m})) -> Sigma<&2, &2, Cd.Val, w => R.Is(D.Imm.den(kd, m), w)>:
  match so:
    case Dr.Sort.num{+u}:
      num.den(m, kd, u, h)
    case Dr.Sort.any{}:
      unit.den(m, kd, h)
    case Dr.Sort.data{}:
      unit.den(m, kd, h)
    case Dr.Sort.free{}:
      unit.den(m, kd, h)

def loose.den(y: Dr.Sym, +so: Dr.Sort, -t: Dr.Tab, -kd: List<&2, Cd.Def>, -r: D.Rho(), h: Ar.Loose(y, kd, r), f: Fits(so, Dr.Tab.look(t, y))) -> Sigma<&2, &2, Cd.Val, w => R.Is(D.Sym.den(kd, r, y), w)>:
  match y:
    case Dr.Sym.imm{+m}:
      imm.den(so, m, kd, f)
    case Dr.Sym.nam{_}:
      h
    case Dr.Sym.con{_, _}:
      h

# What the name of the result stands for
# --------------------------------------

# the value v, stored as so, is right for a pick
def Good(so: Dr.Sort, -v: Cd.Val) -> Data:
  match so:
    case Dr.Sort.num{u}:
      Ns.Says(Dr.Sort.num{u}, v)
    case _:
      R.P3(R.True(R.K.is_ctor(v)), R.True(Ks.Val.is_clean(v)), R.True(Cd.Val.is_data(v)))

def unit.good(m: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(m, s, x, env, r, v), e: R.True(Dr.Look.is_unit(m))) -> Good(Dr.Sort.data{}, v):
  match m:
    case Dr.Look.imm{Fl.Val.ctor{+k, Fl.Val.nil{}}}:
      (%Ki.some.inj(Cd.Val, D.K.ctor(k, Cd.Val.nil{}), v, h) : Good(Dr.Sort.data{}, _); ({==}, ({==}, {==})))
    case Dr.Look.nam{_, _}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.con{_, _}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.lab{_}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.rfl{}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.opq{}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.ctor{_, _}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.nat{_}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.u32{_}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.word{_, _}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.odd{_}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.fun{_, _}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.exp{_, _}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.ctor{_, Fl.Val.con{_, _}}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.lab{_}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.opq{}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.nat{_}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.u32{_}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.word{_, _}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.odd{_}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.nil{}}:
      K.ff(Good(Dr.Sort.data{}, v), e)
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      K.ff(Good(Dr.Sort.data{}, v), e)

def fits.good(so: Dr.Sort, +m: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(m, s, x, env, r, v), f: Fits(so, m)) -> Good(so, v):
  match so:
    case Dr.Sort.num{+u}:
      (%f : Ns.Says(_, v); Ns.look.kind(m, s, x, env, r, v, h))
    case Dr.Sort.any{}:
      unit.good(m, s, x, env, r, v, h, f)
    case Dr.Sort.data{}:
      unit.good(m, s, x, env, r, v, h, f)
    case Dr.Sort.free{}:
      unit.good(m, s, x, env, r, v, h, f)

# The result
# ----------

# K gives v, the one of the values of y1 and y2 that the test of the numbers a and b chooses
def made.ok(so: Dr.Sort, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +y1: Dr.Sym, +y2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +c: Bool,
  +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +e: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, +v: Cd.Val,
  +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c, y1, y2)), v), g: Good(so, v), big: Do.Big(v, x), +j: Cd.Val, +dj: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(Bool.not(c), y1, y2)), j)) ->
  A.Makes(Dr.Tab.node(t, Dr.Node.pick{q, s1, s2, y1, y2}, so), x, env, r, v):
  match so:
    case Dr.Sort.num{+u}:
      (+z, (+ev, k)) = g
      Do.pick.ok(None{}, t, x, env, r, h, q, s1, s2, y1, y2, Dr.Sort.num{u}, a, b, c, d1, d2, e, Unit{}, v, dv, (%Equal.sym(Cd.Val, v, D.K.num(z), ev) : R.True(R.K.is_ctor(_)); Do.num.ctor(z)), (%Equal.sym(Cd.Val, v, D.K.num(z), ev) : R.True(Ks.Val.is_clean(_)); Vd.num.clean(z)),
        (z, (ev, (k, (Unit{}, Do.few.ok(z, x, D.Rho.length(r), (%ev : Do.Big(_, x); big)))))), j, dj)
    case Dr.Sort.any{}:
      (ct, (cl, d)) = g
      Do.pick.ok(None{}, t, x, env, r, h, q, s1, s2, y1, y2, Dr.Sort.any{}, a, b, c, d1, d2, e, Unit{}, v, dv, ct, cl, Unit{}, j, dj)
    case Dr.Sort.data{}:
      (ct, (cl, d)) = g
      Do.pick.ok(None{}, t, x, env, r, h, q, s1, s2, y1, y2, Dr.Sort.data{}, a, b, c, d1, d2, e, Unit{}, v, dv, ct, cl, d, j, dj)
    case Dr.Sort.free{}:
      (ct, (cl, d)) = g
      Do.pick.ok(None{}, t, x, env, r, h, q, s1, s2, y1, y2, Dr.Sort.free{}, a, b, c, d1, d2, e, Unit{}, v, dv, ct, cl, Unit{}, j, dj)

# the state of the result
def ret.ok(+so: Dr.Sort, +c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +y1: Dr.Sym, +y2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +c: Bool, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +er: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, +v: Cd.Val, +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c, y1, y2)), v), g: Good(so, v),
  +gv: He.Gave(x, n, v, gs), j: Sigma<&2, &2, Cd.Val, w => R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(Bool.not(c), y1, y2)), w)>) ->
  R.Right(Dr.Named.ret(Sp.at(c0, e, fs, t, o), Dr.Tab.node(t, Dr.Node.pick{q, s1, s2, y1, y2}, so)), x, env):
  (+w, dj) = j
  Re.ret.ok(Dr.Tab.node(t, Dr.Node.pick{q, s1, s2, y1, y2}, so), Dr.Run.code{c0, e}, fs, t, o, x, env, r, n, Pl.Spot.st(c0, e, fs, t, o, x, env, r, n, xs, gs, sp), v,
    made.ok(so, t, x, env, r, Pl.Spot.tab(c0, e, fs, t, o, x, env, r, n, xs, gs, sp), q, s1, s2, y1, y2, a, b, c, d1, d2, er, v, dv, g, Re.big.gave(x, n, v, gs, gv), w, dj), gs, Pl.Spot.fs(c0, e, fs, t, o, x, env, r, n, xs, gs, sp), gv)

# the run of K ends at the one end, and the other one stands for a value
def ends.ok(c: Bool, +so: Dr.Sort, +c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +y1: Dr.Sym, +y2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +er: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step},
  +f1: Fits(so, Dr.Tab.look(t, y1)), +f2: Fits(so, Dr.Tab.look(t, y2)), h1: Ar.Ends(c, R.Cx.defs(x), r, Cd.Step.next{Cd.State{c0, xs, gs}}, y1, gs), h2: Ar.Ends(Bool.not(c), R.Cx.defs(x), r, Cd.Step.next{Cd.State{c0, xs, gs}}, y2, gs)) ->
  R.Right(Dr.Named.ret(Sp.at(c0, e, fs, t, o), Dr.Tab.node(t, Dr.Node.pick{q, s1, s2, y1, y2}, so)), x, env):
  match c:
    case True{}:
      (+v, (+d, g)) = h1
      ret.ok(so, c0, e, fs, t, o, x, env, r, n, xs, gs, sp, q, s1, s2, y1, y2, a, b, True{}, d1, d2, er, v, d, fits.good(so, Dr.Tab.look(t, y1), y1, x, env, r, v, T.look.ok(t, x, env, r, Pl.Spot.tab(c0, e, fs, t, o, x, env, r, n, xs, gs, sp), y1, v, d), f1),
        He.gave(x, n, Cd.Step.next{Cd.State{c0, xs, gs}}, v, gs, k0, g), loose.den(y2, so, t, R.Cx.defs(x), r, h2, f2))
    case False{}:
      (+v, (+d, g)) = h2
      ret.ok(so, c0, e, fs, t, o, x, env, r, n, xs, gs, sp, q, s1, s2, y1, y2, a, b, False{}, d1, d2, er, v, d, fits.good(so, Dr.Tab.look(t, y2), y2, x, env, r, v, T.look.ok(t, x, env, r, Pl.Spot.tab(c0, e, fs, t, o, x, env, r, n, xs, gs, sp), y2, v, d), f2),
        He.gave(x, n, Cd.Step.next{Cd.State{c0, xs, gs}}, v, gs, k0, g), loose.den(y1, so, t, R.Cx.defs(x), r, h1, f1))

def act.ok(so: Maybe<&2, Dr.Sort>, +c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +y1: Dr.Sym, +y2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +c: Bool, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +er: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step},
  es: {Dr.Sel.sorts(Dr.Look.sort(Dr.Tab.look(t, y1)), Dr.Look.sort(Dr.Tab.look(t, y2)), Dr.Tab.look(t, y1), Dr.Tab.look(t, y2)) == so : Maybe<&2, Dr.Sort>},
  h1: Ar.Ends(c, R.Cx.defs(x), r, Cd.Step.next{Cd.State{c0, xs, gs}}, y1, gs), h2: Ar.Ends(Bool.not(c), R.Cx.defs(x), r, Cd.Step.next{Cd.State{c0, xs, gs}}, y2, gs)) ->
  A.Maybe.right(Dr.Sel.act(so, Sp.at(c0, e, fs, t, o), q, s1, s2, y1, y2), x, env):
  match so:
    case Some{+so0}:
      Ki.p2.use(Fits(so0, Dr.Tab.look(t, y1)), Fits(so0, Dr.Tab.look(t, y2)), R.Right(Dr.Named.ret(Sp.at(c0, e, fs, t, o), Dr.Tab.node(t, Dr.Node.pick{q, s1, s2, y1, y2}, so0)), x, env),
        sorts.fits(Dr.Look.sort(Dr.Tab.look(t, y1)), Dr.Look.sort(Dr.Tab.look(t, y2)), Dr.Tab.look(t, y1), Dr.Tab.look(t, y2), so0, {==}, {==}, es),
        f1 => f2 => ends.ok(c, so0, c0, e, fs, t, o, x, env, r, n, xs, gs, sp, q, s1, s2, y1, y2, a, b, d1, d2, er, k0, f1, f2, h1, h2))
    case None{}:
      Unit{}

# The two ways
# ------------

# the name i is the constant j or k
def pick.way(c: Bool, -r: D.Rho(), +i: Nat, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +d: R.Is(D.Sym.den(kd, r, R.K.pick(c, Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.nil{}}}, Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}})), v)) ->
  R.P2(Ar.Way(c, r, i, j), Ar.Way(Bool.not(c), r, i, k)):
  match c:
    case True{}:
      ((%Equal.sym(Cd.Val, D.K.ctor(j, Cd.Val.nil{}), v, Ki.some.inj(Cd.Val, D.K.ctor(j, Cd.Val.nil{}), v, d)) : R.Is(D.Rho.at(r, i), _); g), Unit{})
    case False{}:
      (Unit{}, (%Equal.sym(Cd.Val, D.K.ctor(k, Cd.Val.nil{}), v, Ki.some.inj(Cd.Val, D.K.ctor(k, Cd.Val.nil{}), v, d)) : R.Is(D.Rho.at(r, i), _); g))

def kn.of(c: Bool, +cx: Dr.Ctx, -E: D.Env, kn: @+k: List<&2, Word(8n)> -> R.Name.known(cx, E, k)) -> Sigma<&1, &1, Ar.Kn(c, cx, E), _ => Ar.Kn(Bool.not(c), cx, E)>:
  match c:
    case True{}:
      (kn, Unit{})
    case False{}:
      (Unit{}, kn)

def ways.ok(p1: Maybe<&2, Dr.Sym>, p2: Maybe<&2, Dr.Sym>, +c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +c: Bool, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +er: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step},
  h1: @+y: Dr.Sym -> @e: {p1 == Some{y} : Maybe<&2, Dr.Sym>} -> Ar.Ends(c, R.Cx.defs(x), r, Cd.Step.next{Cd.State{c0, xs, gs}}, y, gs),
  h2: @+y: Dr.Sym -> @e: {p2 == Some{y} : Maybe<&2, Dr.Sym>} -> Ar.Ends(Bool.not(c), R.Cx.defs(x), r, Cd.Step.next{Cd.State{c0, xs, gs}}, y, gs)) ->
  A.Maybe.right(Dr.Sel.of(p1, p2, Sp.at(c0, e, fs, t, o), q, s1, s2), x, env):
  match p1 p2:
    case Some{+y1} Some{+y2}:
      act.ok(Dr.Sel.sorts(Dr.Look.sort(Dr.Tab.look(t, y1)), Dr.Look.sort(Dr.Tab.look(t, y2)), Dr.Tab.look(t, y1), Dr.Tab.look(t, y2)), c0, e, fs, t, o, x, env, r, n, xs, gs, sp, q, s1, s2, y1, y2, a, b, c, d1, d2, er, k0, {==}, h1(y1, {==}), h2(y2, {==}))
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

def pair.ok(+c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +cx: Dr.Ctx, +i: Nat, +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +c: Bool, +d1: R.Is(D.Sym.den(R.Cx.defs(x), r, s1), D.K.num(a)), +d2: R.Is(D.Sym.den(R.Cx.defs(x), r, s2), D.K.num(b)), +er: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step},
  ks: Sigma<&1, &1, Ar.Kn(c, cx, R.Cx.env(x)), _ => Ar.Kn(Bool.not(c), cx, R.Cx.env(x))>, ws: R.P2(Ar.Way(c, r, i, j), Ar.Way(Bool.not(c), r, i, k))) ->
  A.Maybe.right(Dr.Sel.of(Dr.Arm.end(Dr.Arm.steps(), c0, cx, e, i, j), Dr.Arm.end(Dr.Arm.steps(), c0, cx, e, i, k), Sp.at(c0, e, fs, t, o), q, s1, s2), x, env):
  (kn1, kn2) = ks
  (+w1, +w2) = ws
  +he = Pl.Spot.env(c0, e, fs, t, o, x, env, r, n, xs, gs, sp)
  ways.ok(Dr.Arm.end(Dr.Arm.steps(), c0, cx, e, i, j), Dr.Arm.end(Dr.Arm.steps(), c0, cx, e, i, k), c0, e, fs, t, o, x, env, r, n, xs, gs, sp, q, s1, s2, a, b, c, d1, d2, er, k0,
    y => q1 => Ar.arm.ok(Dr.Arm.steps(), c0, c, cx, R.Cx.env(x), kn1, e, i, j, r, xs, gs, he, w1, y, q1),
    y => q1 => Ar.arm.ok(Dr.Arm.steps(), c0, Bool.not(c), cx, R.Cx.env(x), kn2, e, i, k, r, xs, gs, he, w2, y, q1))

def pick.ok(+c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +i: Nat, +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v),
  kw: R.Known(Dr.Node.pick{q, s1, s2, Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.nil{}}}, Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}}}, R.Cx.env(x), env, r, v), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step}) ->
  A.Maybe.right(Dr.Sel.of(Dr.Arm.end(Dr.Arm.steps(), c0, cx, e, i, j), Dr.Arm.end(Dr.Arm.steps(), c0, cx, e, i, k), Sp.at(c0, e, fs, t, o), q, s1, s2), x, env):
  (_, kc) = hc
  (+a, (+b, (+c, (+d1, (+d2, (+er, (+dv, _))))))) = kw
  pair.ok(c0, e, fs, t, o, x, env, r, n, xs, gs, sp, cx, i, q, s1, s2, a, b, c, d1, d2, er, j, k, k0, kn.of(c, cx, R.Cx.env(x), kc), pick.way(c, r, i, j, k, R.Cx.defs(x), v, g, dv))

def unit.of(s: Dr.Sym, -k: List<&2, Word(8n)>, e: {Dr.Sym.unit_of(s) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}) -> {s == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}:
  match s:
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.nil{}}}:
      Equal.cong(List<&2, Word(8n)>, Dr.Sym, z => Dr.Sym.imm{Fl.Val.ctor{z, Fl.Val.nil{}}}, j, k, Ki.some.inj(List<&2, Word(8n)>, j, k, e))
    case Dr.Sym.imm{Fl.Val.lab{+f0}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.lab{f0}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.rfl{}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.rfl{}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.opq{}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.opq{}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.tup{+f0, +f1, +f2}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.tup{f0, f1, f2}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.nat{+f0}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.nat{f0}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.u32{+f0}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.u32{f0}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.word{+f0, +f1}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.word{f0, f1}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.odd{+f0}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.odd{f0}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.fun{+f0, +f1}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.fun{f0, f1}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.exp{+f0, +f1}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.exp{f0, f1}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.nil{}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.nil{}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.con{+f0, +f1}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.con{f0, f1}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.lab{+f0}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.lab{f0}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.rfl{}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.rfl{}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.opq{}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.opq{}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.tup{+f0, +f1, +f2}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.tup{f0, f1, f2}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.ctor{+f0, +f1}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.ctor{f0, f1}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.nat{+f0}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.nat{f0}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.u32{+f0}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.u32{f0}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.word{+f0, +f1}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.word{f0, f1}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.odd{+f0}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.odd{f0}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.fun{+f0, +f1}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.fun{f0, f1}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.exp{+f0, +f1}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.exp{f0, f1}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.imm{Fl.Val.ctor{+j, Fl.Val.con{+f0, +f1}}}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.imm{Fl.Val.ctor{j, Fl.Val.con{f0, f1}}} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.nam{+j}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.nam{j} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)
    case Dr.Sym.con{+a, +b}:
      Ki.none.some(List<&2, Word(8n)>, {Dr.Sym.con{a, b} == Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}} : Dr.Sym}, k, e)

def units.ok(m1: Maybe<&2, List<&2, Word(8n)>>, m2: Maybe<&2, List<&2, Word(8n)>>, +c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +i: Nat, +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +u1: Dr.Sym, +u2: Dr.Sym, e1: {Dr.Sym.unit_of(u1) == m1 : Maybe<&2, List<&2, Word(8n)>>}, e2: {Dr.Sym.unit_of(u2) == m2 : Maybe<&2, List<&2, Word(8n)>>},
  +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), kw: R.Known(Dr.Node.pick{q, s1, s2, u1, u2}, R.Cx.env(x), env, r, v), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step}) ->
  A.Maybe.right(Dr.Sel.ways(m1, m2, cx, Sp.at(c0, e, fs, t, o), c0, e, i, q, s1, s2), x, env):
  match m1 m2:
    case Some{+j} Some{+k}:
      pick.ok(c0, e, fs, t, o, x, env, r, n, xs, gs, sp, cx, hc, i, q, s1, s2, j, k, v, g,
        (%unit.of(u1, j, e1) : R.Known(Dr.Node.pick{q, s1, s2, _, Dr.Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}}}, R.Cx.env(x), env, r, v); (%unit.of(u2, k, e2) : R.Known(Dr.Node.pick{q, s1, s2, u1, _}, R.Cx.env(x), env, r, v); kw)), k0)
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

# LAW: a case of one of two constants, whose ways end with numbers of one kind or with
# constants, is one of these two
def select.ok(l: Dr.Look, -s: Dr.Sym, +c0: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c0, e, fs, t, o, x, env, r, n, xs, gs),
  +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +v: Cd.Val, hl: T.Look.is(l, s, x, env, r, v), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c0, xs, gs}} : Cd.Step}) -> A.Maybe.right(Dr.St.select(l, cx, Sp.at(c0, e, fs, t, o), c0, e), x, env):
  match l:
    case Dr.Look.imm{_}:
      Unit{}
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pick{+q, +s1, +s2, +u1, +u2}, +so, +up}}:
      (_, (g, (_, (_, (kw, _))))) = hl
      units.ok(Dr.Sym.unit_of(u1), Dr.Sym.unit_of(u2), c0, e, fs, t, o, x, env, r, n, xs, gs, sp, cx, hc, i, q, s1, s2, u1, u2, {==}, {==}, v, g, kw, k0)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.any{}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.row{_}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.ctor{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.norm{_}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.view{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.rest{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.open{_}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}}:
      Unit{}
