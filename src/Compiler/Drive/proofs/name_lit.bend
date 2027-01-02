# Drive: names for constants of the plain code
# ============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_kit.bend as K
import ./act_spec.bend as A
import ./name_const.bend as C
import ./name_pair.bend as N
import ../../../Shared/proofs/split.bend as By

# Numbers
# -------

# m is the constant that the value v is; in: the fields of a constructor, when v is what
# follows its label
def Lit.is(m: Maybe<&2, Fl.Val>, in: Bool, +kd: List<&2, Cd.Def>, -v: Cd.Val) -> Data:
  match m in:
    case Some{w} False{}:
      R.Is(D.Imm.den(kd, w), v)
    case Some{vs} True{}:
      Sigma<&2, &2, Cd.Val, ys => R.P2(R.Is(C.Imms.den(kd, vs), ys), {D.K.row(ys) == v : Cd.Val})>
    case None{} _:
      Unit

def lit.con(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, +kd: List<&2, Cd.Def>, +a: Cd.Val, -b: Cd.Val, h: Lit.is(m, False{}, kd, a), g: Lit.is(n, True{}, kd, b)) ->
  Lit.is(Fc.Fields.con(m, n), True{}, kd, Cd.Val.tup{Bk.Quan.Q1{}, a, b}):
  match m n:
    case Some{+x} Some{+xs}:
      (+ys, g1) = g
      (d, e) = g1
      (Cd.Val.con{a, ys}, (K.con.mk(D.Imm.den(kd, x), C.Imms.den(kd, xs), a, ys, h, d), Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.tup{Bk.Quan.Q1{}, a, z}, D.K.row(ys), b, e)))
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

# what Face says of a constant
def lit.const(v: Cd.Val, in: Bool, +kd: List<&2, Cd.Def>) -> Lit.is(Fc.Lit.const(v, in), in, kd, v):
  match v in:
    case Cd.Val.lab{+k} True{}:
      By.bool.of(Sd.Name.is_eq(k, Pg.Program.name.unit()), ok => Lit.is(Fc.Fields.end(ok), True{}, kd, Cd.Val.lab{k}), e => (Cd.Val.nil{}, ({==}, (%K.name.eq(k, Pg.Program.name.unit(), e) : {Cd.Val.lab{_} == Cd.Val.lab{k} : Cd.Val}; {==}))), e => Unit{})
    case Cd.Val.lab{_} False{}:
      {==}
    case Cd.Val.tup{Bk.Quan.Q1{}, +a, +b} True{}:
      lit.con(Fc.Lit.const(a, False{}), Fc.Lit.const(b, in), kd, a, b, lit.const(a, False{}, kd), lit.const(b, in, kd))
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{+k}, +b} False{}:
      By.maybe(Fl.Val, Fc.Lit.const(b, True{}), m => @g: Lit.is(m, True{}, kd, b) -> Lit.is(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))), False{}, kd, Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, b}), g => Unit{}, value => g => (+value = value; {\{None: e2 => g2 => Unit{}; \{Some: value2 => e2 => \{Tuple: fst => \{Tuple: fst1 => snd1 => (%snd1 : {D.Imm.den(kd, value2) == Some{Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, _}} : Maybe<&2, Cd.Val>}; C.flat.pack(k, value, kd, value2, fst, e2, fst1)); \{}}; \{}}; \{}}} : @m2: Maybe<&2, Fl.Val> -> @e2: {Fc.Val.flat(Fl.Val.pack(k, value)) == m2 : Maybe<&2, Fl.Val>} -> @g2: Lit.is(Some{value}, True{}, kd, b) -> Lit.is(m2, False{}, kd, Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, b})}(Maybe.bind(&2, Fl.Val, Fl.Val, Some{value}, vs => Fc.Val.flat(Fl.Val.pack(k, vs))), {==}, g)))(lit.const(b, True{}, kd))
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.rfl{}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.opq{}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.tup{_, _, _}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.fun{_, _, _}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.exp{_, _}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.pap{_, _, _}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.nil{}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.con{_, _}, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _} True{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _} False{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _} True{}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _} False{}:
      Unit{}
    case Cd.Val.rfl{} _:
      Unit{}
    case Cd.Val.opq{} _:
      Unit{}
    case Cd.Val.fun{_, _, _} _:
      Unit{}
    case Cd.Val.exp{_, _} _:
      Unit{}
    case Cd.Val.pap{_, _, _} _:
      Unit{}
    case Cd.Val.nil{} _:
      Unit{}
    case Cd.Val.con{_, _} _:
      Unit{}

# the number that a constant is
def lit.number(v: Cd.Val, +kd: List<&2, Cd.Def>) -> Lit.is(Fc.Lit.number(v), False{}, kd, v):
  match v:
    case Cd.Val.tup{+q, Cd.Val.lab{+k}, +b}:
      {\{Nt.Special.none: Unit{}; \{Nt.Special.zero: lit.const(v, False{}, kd); \{Nt.Special.succ: lit.const(v, False{}, kd); \{Nt.Special.wnil: lit.const(v, False{}, kd); \{Nt.Special.wcon: lit.const(v, False{}, kd); \{Nt.Special.u32: lit.const(v, False{}, kd); \{}}}}}}} : @s2: Nt.Special -> Lit.is(Fc.Lit.number.if(s2, u => Fc.Lit.const(v, False{})), False{}, kd, v)}(Nt.Special.of(k))
    case Cd.Val.tup{_, Cd.Val.rfl{}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.opq{}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.tup{_, _, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.fun{_, _, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.exp{_, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.pap{_, _, _}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.nil{}, _}:
      Unit{}
    case Cd.Val.tup{_, Cd.Val.con{_, _}, _}:
      Unit{}
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

# next names the value v from a symbol for the value u
def with.makes(m: Dr.Named, next: Dr.Sym -> Dr.Tab -> Dr.Named, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -u: Cd.Val, -v: Cd.Val, h: A.Makes(m, x, env, r, u),
  f: @+s: Dr.Sym -> @+t: Dr.Tab -> @+p: D.Rho() -> @+g: R.Grown(r, p) -> @+k: R.TabOk(t, x, env, p) -> @+q: R.Is(D.Sym.den(R.Cx.defs(x), p, s), u) -> A.Makes(next(s, t), x, env, p, v)) -> A.Makes(Dr.Named.with(m, next), x, env, r, v):
  match m:
    case Dr.Named{+s, +t}:
      (+p, h1) = h
      (+g, h2) = h1
      (k, q) = h2
      {\{Dr.Named: _ => _ => \{Tuple: +q2 => \{Tuple: a => b => (q2, (N.grown.trans(r, p, q2, g, a), b)); \{}}; \{}}; \{}} : @m2: Dr.Named -> @h3: A.Makes(m2, x, env, p, v) -> A.Makes(m2, x, env, r, v)}(next(s, t), f(s, t, p, g, k, q))

def const.term(v: Cd.Val, c: R.True(Ks.Val.is_const(v))) -> R.True(Ks.Val.is_term(v)):
  match v:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      c
    case Cd.Val.con{_, _}:
      c

# the constant v
def lit.named(v: Cd.Val, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +c: R.True(Ks.Val.is_const(v))) -> A.Makes(Dr.Lit.named(v, t), x, env, r, v):
  match v:
    case Cd.Val.lab{+k}:
      N.same.makes(t, x, env, r, h, Dr.Sym.lab(k), Cd.Val.lab{k}, {==})
    case Cd.Val.rfl{}:
      N.same.makes(t, x, env, r, h, Dr.Sym.imm{Fl.Val.rfl{}}, v, {==})
    case Cd.Val.tup{+q, +a, +b}:
      +ca = {K.and.l(Ks.Val.is_const(a), Ks.Val.is_const(b), c) : R.True(Ks.Val.is_const(a))}
      +cb = {K.and.r(Ks.Val.is_const(a), Ks.Val.is_const(b), c) : R.True(Ks.Val.is_const(b))}
      +w = {v : Cd.Val}
      By.maybe(Fl.Val, Fc.Lit.number(w), m => @i: Lit.is(m, False{}, R.Cx.defs(x), w) -> A.Makes(Dr.Lit.or(m, t, t2 => Dr.Named.with(Dr.Lit.named(a, t2), y => t3 => Dr.Named.with(Dr.Lit.named(b, t3), z => t4 => Dr.Pair.named(q, t4, y, z)))), x, env, r, w), i => with.makes(Dr.Lit.named(a, t), y => t3 => Dr.Named.with(Dr.Lit.named(b, t3), z => t4 => Dr.Pair.named(q, t4, y, z)), x, env, r, a, w, lit.named(a, t, x, env, r, h, ca), +y => +t3 => +p => +g => +k => +e => with.makes(Dr.Lit.named(b, t3), z => t4 => Dr.Pair.named(q, t4, y, z), x, env, p, b, w, lit.named(b, t3, x, env, p, k, cb), +z => +t4 => +p2 => +g2 => +k2 => +e2 => N.named(q, t4, x, env, p2, k2, y, z, a, b, T.sym.grow(R.Cx.defs(x), p, p2, g2, y, a, e), e2, const.term(a, ca), const.term(b, cb)))), +w2 => i => N.same.makes(t, x, env, r, h, Dr.Sym.imm{w2}, w, i))(lit.number(w, R.Cx.defs(x)))
    case Cd.Val.opq{}:
      K.ff(A.Makes(Dr.Lit.named(v, t), x, env, r, v), c)
    case Cd.Val.fun{_, _, _}:
      K.ff(A.Makes(Dr.Lit.named(v, t), x, env, r, v), c)
    case Cd.Val.exp{_, _}:
      K.ff(A.Makes(Dr.Lit.named(v, t), x, env, r, v), c)
    case Cd.Val.pap{_, _, _}:
      K.ff(A.Makes(Dr.Lit.named(v, t), x, env, r, v), c)
    case Cd.Val.nil{}:
      K.ff(A.Makes(Dr.Lit.named(v, t), x, env, r, v), c)
    case Cd.Val.con{_, _}:
      K.ff(A.Makes(Dr.Lit.named(v, t), x, env, r, v), c)

def A.lit.named(t, x, env, r, h, v, c):
  lit.named(v, t, x, env, r, h, c)
