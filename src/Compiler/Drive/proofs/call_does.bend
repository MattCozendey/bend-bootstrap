# Calls: the result of an operation
# =================================
#
# Dr.Does.named gives a name for the value that the operation gives (call_num.bend,
# Does.val): a constant, or a node that says how to make it.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as L
import ../../Native/impl.bend as Nt
import ../../Native/proofs/calc.bend as Nc
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./tab_names.bend as Tn
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./val_num.bend as Vn
import ./val_den.bend as Vd
import ./val_words.bend as Vw
import ./name_pair.bend as Np
import ./call_num.bend as Nu
import ./call_words.bend as Wo
import ./trie_kit.bend as Tk2
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A1

# Kinds
# -----

# the number that m gives, if any, is of the kind t
def Gives(m: Maybe<&2, Nt.Number>, t: Nt.Num) -> Bool:
  match m:
    case Some{z}:
      Nt.Num.is_eq(Nt.Num.of(z), t)
    case None{}:
      True{}

def kind.if(b: Bool, -z: Nt.Number, -t: Nt.Num, h: K1.Yes(Nt.Num.is_eq(Nt.Num.of(z), t))) -> K1.Yes(Gives(Nt.Number.if(b, z), t)):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def flo.kind(two: Bool, -o: F32.Flo, x: Maybe<&2, Word(32n)>, y: Maybe<&2, Word(32n)>) -> K1.Yes(Gives(Nt.Flo.number(two, o, x, y), Nt.Num.word{32n})):
  match two x y:
    case True{} Some{_} Some{_}: {==}
    case True{} Some{_} None{}: {==}
    case True{} None{} Some{_}: {==}
    case True{} None{} None{}: {==}
    case False{} Some{_} _: {==}
    case False{} None{} _: {==}

# an operation gives a number of its kind
def value.kind(p: Nt.Prim, a: Nt.Arg.Of(Nt.Prim.first(p)), b: Nt.Arg.Of(Nt.Prim.second(p))) -> K1.Yes(Gives(Nt.Prim.value(p, a, b), Nt.Prim.num(p))):
  match p a b:
    case Nt.Prim.f32{+o} +x y: {\{True: y0 => flo.kind(True{}, o, Nt.Number.float(x), Nt.Number.float(y0)); \{False: _ => flo.kind(False{}, o, Nt.Number.float(x), None{}); \{}}} : @two2: Bool -> @y2: Nt.Arg.Of(Bool.pick(Nt.Arg, two2, Nt.Arg.number{}, Nt.Arg.none{})) -> K1.Yes(Gives(Nt.Flo.value(two2, o, x, y2), Nt.Num.word{32n}))}(F32.Flo.is_two(o), y)
    case Nt.Prim.nat_pred{} 0n _: {==}
    case Nt.Prim.nat_pred{} 1n+_ _: {==}
    case Nt.Prim.word_tail{_} Nt.Bits{0n, _} _: {==}
    case Nt.Prim.word_tail{+m} Nt.Bits{1n+(+n), WCon{_, +w}} _: By.bool.of(Nat.is_eq(m, n), b2 => K1.Yes(Gives(Nt.Number.if(b2, Nt.Number.word{n, w}), Nt.Num.word{m})), e => (%K1.eq.nat(m, n, e) : K1.Yes(Nat.is_eq(_, m)); K1.eq.refl(m)), e => {==})
    case Nt.Prim.u32_count{_} _ _: {==}
    case Nt.Prim.u32_fit{+m} U32{+w} _: kind.if(Nat.is_le(m, 32n), Nt.Number.word{m, Sd.Word.resize(32n, m, w)}, Nt.Num.word{m}, K1.eq.refl(m))
    case Nt.Prim.word_u32{+m} Nt.Bits{+n, +w} _: kind.if(Nat.is_eq(m, n), Nt.Number.u32{U32{Sd.Word.resize(n, 32n, w)}}, Nt.Num.u32{}, {==})
    case Nt.Prim.word_nat{+m} Nt.Bits{+n, +w} _: kind.if(Nat.is_eq(m, n), Nt.Number.nat{Word.to_nat(n, w)}, Nt.Num.nat{}, {==})
    case Nt.Prim.nat_add{} _ _: {==}
    case Nt.Prim.nat_sub{} _ _: {==}
    case Nt.Prim.nat_mul{} _ _: {==}
    case Nt.Prim.nat_div{} _ _: {==}
    case Nt.Prim.nat_mod{} _ _: {==}
    case Nt.Prim.nat_double{} _ _: {==}
    case Nt.Prim.u32_add{} _ _: {==}
    case Nt.Prim.u32_sub{} _ _: {==}
    case Nt.Prim.u32_mul{} _ _: {==}
    case Nt.Prim.u32_div{} _ _: {==}
    case Nt.Prim.u32_mod{} _ _: {==}
    case Nt.Prim.u32_and{} _ _: {==}
    case Nt.Prim.u32_or{} _ _: {==}
    case Nt.Prim.u32_xor{} _ _: {==}
    case Nt.Prim.u32_not{} _ _: {==}
    case Nt.Prim.u32_inc{} _ _: {==}
    case Nt.Prim.u32_shl{} _ _: {==}
    case Nt.Prim.u32_shr{} _ _: {==}
    case Nt.Prim.u32_shln{} _ _: {==}
    case Nt.Prim.u32_shrn{} _ _: {==}
    case Nt.Prim.u32_to_nat{} _ _: {==}
    case Nt.Prim.u32_from_nat{} _ _: {==}
    case Nt.Prim.u32_word{} U32{_} _: {==}

def prim.kind(+p: Nt.Prim, +x: Nt.Number, +y: Nt.Number) -> K1.Yes(Gives(Nt.Prim.run(p, x, y), Nt.Prim.num(p))):
  Nc.run(p, x, y, m => K1.Yes(Gives(m, Nt.Prim.num(p))), {==}, a => b => value.kind(p, a, b))

def lt.kind(a: Nt.Number, b: Nt.Number, -c: Bool, h: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>}) -> Vn.Of(b, Nt.Num.of(a)):
  match a b:
    case Nt.Number.nat{_} Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_} Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{+n, +w} Nt.Number.word{+m, +v}:
      By.bool.of(Nat.is_eq(n, m), b2 => @h2: {Nt.Rel.word(b2, Nt.Rel.lt{}, Word.to_nat(n, w), Word.to_nat(m, v)) == Some{c} : Maybe<&2, Bool>} -> K1.Yes(Nat.is_eq(m, n)), e => h2 => (%K1.eq.nat(n, m, e) : K1.Yes(Nat.is_eq(_, n)); K1.eq.refl(n)), e => h2 => K1.none.some(Bool, K1.Yes(Nat.is_eq(m, n)), c, h2))(h)
    case Nt.Number.nat{+n} Nt.Number.u32{+m}:
      K1.none.some(Bool, Vn.Of(b, Nt.Num.of(a)), c, h)
    case Nt.Number.nat{+n} Nt.Number.word{+m, +v}:
      K1.none.some(Bool, Vn.Of(b, Nt.Num.of(a)), c, h)
    case Nt.Number.u32{+n} Nt.Number.nat{+m}:
      K1.none.some(Bool, Vn.Of(b, Nt.Num.of(a)), c, h)
    case Nt.Number.u32{+n} Nt.Number.word{+m, +v}:
      K1.none.some(Bool, Vn.Of(b, Nt.Num.of(a)), c, h)
    case Nt.Number.word{+n, +w} Nt.Number.nat{+m}:
      K1.none.some(Bool, Vn.Of(b, Nt.Num.of(a)), c, h)
    case Nt.Number.word{+n, +w} Nt.Number.u32{+m}:
      K1.none.some(Bool, Vn.Of(b, Nt.Num.of(a)), c, h)

# What the optimizer sees of a number
# -----------------------------------

# l is what it sees of the number a: a constant is stored as one
def Lit(l: Dr.Look, -a: Nt.Number) -> Data:
  match l:
    case Dr.Look.imm{v}:
      {v == Fl.Number.val(a) : Fl.Val}
    case _:
      Unit

# the symbol s stands for the number a
def Num(+t: Dr.Tab, +s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -a: Nt.Number) -> Data:
  K1.P2(R.is.num(x, r, s, a), Lit(Dr.Tab.look(t, s), a))

def num.den(+t: Dr.Tab, +s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -a: Nt.Number, n: Num(t, s, x, r, a)) -> R.is.num(x, r, s, a):
  (d, _) = n
  d

def num.lit(+t: Dr.Tab, +s: Dr.Sym, -x: R.Cx, -r: D.Rho(), -a: Nt.Number, n: Num(t, s, x, r, a)) -> Lit(Dr.Tab.look(t, s), a):
  (_, l) = n
  l

# K held the value v
def Big(-v: Cd.Val, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, w => K1.P2(R.Ever(x, w), Ki.Le(Wo.one(v), w))>

# a number that K held is small enough
def few.ok(z: Nt.Number, -x: R.Cx, +i: Nat, h: Big(D.K.num(z), x)) -> R.Few(z, x, i):
  match z:
    case Nt.Number.nat{+n}:
      (+w, p) = h
      (e, l) = p
      +d = Nat.double(n)
      (w, (e, L.le([d, Nat.double(d), Wo.one(D.K.nat(n)), w, Nat.double(i)], [L.F{L.V{0n}, L.V{1n}}, L.f.P15(), L.F{L.V{2n}, L.V{3n}}], L.V{0n}, L.P{L.V{3n}, L.V{4n}}, (A1.le.double(d), ((%Vw.nat.size(n) : Ki.Le(_, Wo.one(D.K.nat(n))); K1.le.refl(Wo.one(D.K.nat(n)))), (l, {==}))))))
    case Nt.Number.u32{_}:
      Unit{}
    case Nt.Number.word{_, _}:
      Unit{}

def imm.num(-kd: List<&2, Cd.Def>, z: Nt.Number) -> R.Is(D.Imm.den(kd, Fl.Number.val(z)), D.K.num(z)):
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def num.ctor(z: Nt.Number) -> K1.Yes(R.K.is_ctor(D.K.num(z))):
  match z:
    case Nt.Number.nat{0n}:
      {==}
    case Nt.Number.nat{1n+_}:
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{+n, w}:
      match n:
        case 0n:
          match w:
            case WNil{}:
              {==}
        case 1n+_:
          match w:
            case WCon{_, _}:
              {==}

# Primitives
# ----------

# the constant m, if any, is the number z
def Folded(m: Maybe<&2, Fl.Val>, -z: Nt.Number) -> Data:
  match m:
    case Some{v}:
      {v == Fl.Number.val(z) : Fl.Val}
    case None{}:
      Unit

def prim.fold(l1: Dr.Look, l2: Dr.Look, +p: Nt.Prim, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number, e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, h1: Lit(l1, a), h2: Lit(l2, b)) -> Folded(Dr.Prim.fold(p, l1, l2), z):
  match l1 l2:
    case Dr.Look.imm{+i} Dr.Look.imm{+j}:
      -t1 = Fl.Number.val(z)
      %Equal.sym(Fl.Val, i, Fl.Number.val(a), h1) : Folded(Dr.Prim.fold(p, Dr.Look.imm{_}, l2), z)
      %Equal.sym(Fl.Val, j, Fl.Number.val(b), h2) : Folded(Dr.Prim.fold(p, Dr.Look.imm{Fl.Number.val(a)}, Dr.Look.imm{_}), z)
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)), Some{t1}, Vn.prim.gives(p, a, b, z, e)) : Folded(Maybe.bind(&2, Fl.Val, Fl.Val, _, +v => Dr.Val.small(v, Fl.Val.number(v))), z)
      %Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(t1), Some{z}, Vn.num.number(z)) : Folded(Dr.Val.small(t1, _), z)
      By.bool(Nt.Wd.is_none(Nt.Number.wd(z)), b2 => Folded(Dr.Val.small.if(b2, t1), z), Unit{}, {==})
    case Dr.Look.imm{_} Dr.Look.nam{_, _}:
      Unit{}
    case Dr.Look.imm{_} Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, _} _:
      Unit{}
    case Dr.Look.con{_, _} _:
      Unit{}

def prim.few(m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number,
  +d1: R.is.num(x, r, s1, a), +d2: R.is.num(x, r, s2, b), +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, f: Folded(m, z), g: R.Few(z, x, D.Rho.length(r))) ->
  A.Makes(Dr.Prim.named.of(m, t, p, s1, s2), x, env, r, D.K.num(z)):
  match m:
    case Some{+v}:
      Np.same.makes(t, x, env, r, h, Dr.Sym.imm{v}, D.K.num(z), (%Equal.sym(Fl.Val, v, Fl.Number.val(z), f) : R.Is(D.Imm.den(R.Cx.defs(x), _), D.K.num(z)); imm.num(R.Cx.defs(x), z)))
    case None{}:
      +q = D.Rho.snoc(r, Some{D.K.num(z)})
      Np.node.makes(t, x, env, r, h, Dr.Node.prim{p, s1, s2}, Dr.Sort.num{Nt.Prim.num(p)}, D.K.num(z), Vd.num.clean(z), Unit{},
        (a, (b, (z, (T.sym.grow(R.Cx.defs(x), r, q, Np.grown.snoc(r, Some{D.K.num(z)}), s1, D.K.num(a), d1), (T.sym.grow(R.Cx.defs(x), r, q, Np.grown.snoc(r, Some{D.K.num(z)}), s2, D.K.num(b), d2), (e, {==})))))),
        (z, ({==}, ((%e : K1.Yes(Gives(_, Nt.Prim.num(p))); prim.kind(p, a, b) : K1.Yes(Gives(Some{z}, Nt.Prim.num(p)))), (Unit{}, g)))))

def prim.ok(m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +z: Nt.Number,
  +d1: R.is.num(x, r, s1, a), +d2: R.is.num(x, r, s2, b), +e: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}, f: Folded(m, z), g: Big(D.K.num(z), x)) ->
  A.Makes(Dr.Prim.named.of(m, t, p, s1, s2), x, env, r, D.K.num(z)):
  prim.few(m, t, x, env, r, h, p, s1, s2, a, b, z, d1, d2, e, f, few.ok(z, x, D.Rho.length(r), g))

# Tests of two numbers
# --------------------

# the test m, if it is known, says c
def Said(m: Maybe<&2, Bool>, -c: Bool) -> Data:
  match m:
    case Some{b}:
      {b == c : Bool}
    case None{}:
      Unit

def rel.fold(l1: Dr.Look, l2: Dr.Look, +q: Nt.Rel, +a: Nt.Number, +b: Nt.Number, +c: Bool, e: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, h1: Lit(l1, a), h2: Lit(l2, b)) -> Said(Dr.Rel.fold(q, l1, l2), c):
  match l1 l2:
    case Dr.Look.imm{+i} Dr.Look.imm{+j}:
      -t1 = Fl.Rel.run(q, Fl.Number.val(a), Fl.Number.val(b))
      %Equal.sym(Fl.Val, i, Fl.Number.val(a), h1) : Said(Fl.Rel.run(q, _, j), c)
      %Equal.sym(Fl.Val, j, Fl.Number.val(b), h2) : Said(Fl.Rel.run(q, Fl.Number.val(a), _), c)
      %Equal.sym(Maybe<&2, Bool>, t1, Some{c}, (%e : {t1 == _ : Maybe<&2, Bool>}; Vn.rel.run(q, a, b))) : Said(_, c)
      {==}
    case Dr.Look.imm{_} Dr.Look.nam{_, _}:
      Unit{}
    case Dr.Look.imm{_} Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, _} _:
      Unit{}
    case Dr.Look.con{_, _} _:
      Unit{}

# u when c says so, else w
def choose(c: Bool, u: Cd.Val, w: Cd.Val) -> Cd.Val:
  match c:
    case True{}:
      u
    case False{}:
      w

def choose.den(c: Bool, +kd: List<&2, Cd.Def>, +r: D.Rho(), +su: Dr.Sym, +sw: Dr.Sym, +u: Cd.Val, +w: Cd.Val, du: R.Is(D.Sym.den(kd, r, su), u), dw: R.Is(D.Sym.den(kd, r, sw), w)) -> R.Is(D.Sym.den(kd, r, R.K.pick(c, su, sw)), choose(c, u, w)):
  match c:
    case True{}:
      du
    case False{}:
      dw

def choose.all(-P: Cd.Val -> Bool, c: Bool, -u: Cd.Val, -w: Cd.Val, hu: K1.Yes(P(u)), hw: K1.Yes(P(w))) -> K1.Yes(P(choose(c, u, w))):
  match c:
    case True{}:
      hu
    case False{}:
      hw

# what the test m chooses
def pick.use(m: Maybe<&2, Bool>, +u: Cd.Val, +w: Cd.Val, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Pick.val(m, u, w) == Some{v} : Maybe<&2, Cd.Val>}, f: @+c: Bool -> @+q: {m == Some{c} : Maybe<&2, Bool>} -> G(choose(c, u, w))) -> G(v):
  match m:
    case Some{True{}}:
      (%K1.some.inj(Cd.Val, u, v, e) : G(_); f(True{}, {==}))
    case Some{False{}}:
      (%K1.some.inj(Cd.Val, w, v, e) : G(_); f(False{}, {==}))
    case None{}:
      K1.none.some(Cd.Val, G(v), v, e)

# a name for the one of the values of su and sw that the numbers choose, which is v; j: the
# other one
def pick.ok(m: Maybe<&2, Bool>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +su: Dr.Sym, +sw: Dr.Sym, +so: Dr.Sort, +a: Nt.Number, +b: Nt.Number, +c: Bool,
  +d1: R.is.num(x, r, s1, a), +d2: R.is.num(x, r, s2, b), +e: {Nt.Rel.run(q, a, b) == Some{c} : Maybe<&2, Bool>}, f: Said(m, c), +v: Cd.Val,
  +dv: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c, su, sw)), v), +ct: K1.Yes(R.K.is_ctor(v)), +cl: K1.Yes(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, D.Rho.length(r), env, v),
  +j: Cd.Val, dj: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(Bool.not(c), su, sw)), j)) ->
  A.Makes(Dr.Pick.named.of(m, t, q, s1, s2, su, sw, so), x, env, r, v):
  match m:
    case Some{True{}}:
      Np.same.makes(t, x, env, r, h, su, v, (%Equal.sym(Bool, True{}, c, f) : R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(_, su, sw)), v); dv))
    case Some{False{}}:
      Np.same.makes(t, x, env, r, h, sw, v, (%Equal.sym(Bool, False{}, c, f) : R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(_, su, sw)), v); dv))
    case None{}:
      +p = D.Rho.snoc(r, Some{v})
      +gr = {Np.grown.snoc(r, Some{v}) : R.Grown(r, p)}
      Np.node.makes(t, x, env, r, h, Dr.Node.pick{q, s1, s2, su, sw}, so, v, cl, Unit{},
        (a, (b, (c, (T.sym.grow(R.Cx.defs(x), r, p, gr, s1, D.K.num(a), d1), (T.sym.grow(R.Cx.defs(x), r, p, gr, s2, D.K.num(b), d2), (e, (T.sym.grow(R.Cx.defs(x), r, p, gr, R.K.pick(c, su, sw), v, dv),
          (ct, (j, T.sym.grow(R.Cx.defs(x), r, p, gr, R.K.pick(Bool.not(c), su, sw), j, dj)))))))))), g)

# The Bool that says whether the numbers are so
# ---------------------------------------------

def rel.dir(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +q: Nt.Rel, +neg: Bool, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, n1: Num(t, s1, x, r, a), n2: Num(t, s2, x, r, b),
  -v: Cd.Val, e: {Nu.Pick.val(Nt.Rel.run(q, a, b), D.K.bool(Bool.not(neg)), D.K.bool(neg)) == Some{v} : Maybe<&2, Cd.Val>}) ->
  A.Makes(Dr.Pick.named(t, q, s1, s2, Dr.Sym.bool(Bool.not(neg)), Dr.Sym.bool(neg), Dr.Sort.data{}), x, env, r, v):
  (d1, l1) = n1
  (d2, l2) = n2
  +t3 = Dr.Sym.bool(neg)
  +t2 = Dr.Sym.bool(Bool.not(neg))
  +t1 = D.K.bool(Bool.not(neg))
  pick.use(Nt.Rel.run(q, a, b), t1, D.K.bool(neg), w => A.Makes(Dr.Pick.named(t, q, s1, s2, t2, t3, Dr.Sort.data{}), x, env, r, w), v, e,
    c => k => pick.ok(Dr.Rel.fold(q, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2)), t, x, env, r, h, q, s1, s2, t2, t3, Dr.Sort.data{}, a, b, c, d1, d2, k,
      rel.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), q, a, b, c, k, l1, l2), choose(c, t1, D.K.bool(neg)),
      choose.den(c, R.Cx.defs(x), r, t2, t3, t1, D.K.bool(neg), {==}, {==}), choose.all(z => R.K.is_ctor(z), c, t1, D.K.bool(neg), {==}, {==}),
      choose.all(z => Ks.Val.is_clean(z), c, t1, D.K.bool(neg), {==}, {==}), choose.all(z => Cd.Val.is_data(z), c, t1, D.K.bool(neg), {==}, {==}),
      choose(Bool.not(c), t1, D.K.bool(neg)), choose.den(Bool.not(c), R.Cx.defs(x), r, t2, t3, t1, D.K.bool(neg), {==}, {==})))

# A table with one name more
# --------------------------

def look.old(s: Dr.Sym, t: Dr.Tab, +e: Dr.Ent, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), -v: Cd.Val, d: R.is.defs(x, r, s, v)) ->
  {Dr.Tab.look(Dr.Tab.add(t, e), s) == Dr.Tab.look(t, s) : Dr.Look}:
  match s t:
    case Dr.Sym.nam{+i} Dr.Tab{+es, +m, +n}:
      (_, p) = h
      (l, _) = p
      %Tk2.at.add(es, m, n, i, e, (%Equal.sym(Nat, m, D.Rho.length(r), l) : K1.Yes(Nat.is_lt(i, _)); Tn.length.at(r, i, v, d))) : {Dr.Look.of(i, Dr.Tab.at(Dr.Tab.add(t, e), i)) == Dr.Look.of(i, _) : Dr.Look}
      {==}
    case Dr.Sym.imm{_} _:
      {==}
    case Dr.Sym.con{_, _} _:
      {==}

def Named.tab(m: Dr.Named) -> Dr.Tab:
  match m:
    case Dr.Named{_, t}:
      t

# a number looks the same once the test has a name
def pick.keeps(m: Maybe<&2, Bool>, +t: Dr.Tab, +q: Nt.Rel, +s1: Dr.Sym, +s2: Dr.Sym, +su: Dr.Sym, +sw: Dr.Sym, +so: Dr.Sort, +s: Dr.Sym, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), -a: Nt.Number, n: Num(t, s, x, r, a)) ->
  Lit(Dr.Tab.look(Named.tab(Dr.Pick.named.of(m, t, q, s1, s2, su, sw, so)), s), a):
  match m:
    case Some{True{}}:
      (_, l) = n
      l
    case Some{False{}}:
      (_, l) = n
      l
    case None{}:
      (d, l) = n
      %Equal.sym(Dr.Look, Dr.Tab.look(Dr.Tab.add(t, Dr.Ent{m, Dr.Node.pick{q, s1, s2, su, sw}, so, m}), s), Dr.Tab.look(t, s), look.old(s, t, Dr.Ent{m, Dr.Node.pick{q, s1, s2, su, sw}, so, m}, x, env, r, h, D.K.num(a), d)) : Lit(_, a)
      l

def makes.trans(m: Dr.Named, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), +p: D.Rho(), g: R.Grown(r, p), -v: Cd.Val, h: A.Makes(m, x, env, p, v)) -> A.Makes(m, x, env, r, v):
  match m:
    case Dr.Named{_, _}:
      (+q, b) = h
      (k, c) = b
      (q, (Np.grown.trans(r, p, q, g, k), c))

# How two numbers compare
# -----------------------

def less.use(m1: Maybe<&2, Bool>, m2: Maybe<&2, Bool>, +u: Cd.Val, +w: Cd.Val, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Less.val(Nu.Pick.val(m1, u, w), m2) == Some{v} : Maybe<&2, Cd.Val>},
  f: @+c: Bool -> @+q: {m1 == Some{c} : Maybe<&2, Bool>} -> @+c2: Bool -> @+q2: {m2 == Some{c2} : Maybe<&2, Bool>} -> G(choose(c2, Nu.Name.val(Nt.Name.lt()), choose(c, u, w)))) -> G(v):
  match m1:
    case Some{True{}}:
      pick.use(m2, Nu.Name.val(Nt.Name.lt()), u, G, v, e, c2 => q2 => f(True{}, {==}, c2, q2))
    case Some{False{}}:
      pick.use(m2, Nu.Name.val(Nt.Name.lt()), w, G, v, e, c2 => q2 => f(False{}, {==}, c2, q2))
    case None{}:
      K1.none.some(Cd.Val, G(v), v, e)

def most.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +u: Nt.Num, +s1: Dr.Sym, +s2: Dr.Sym, +su: Dr.Sym, +sw: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +i: Nt.Number, +j: Nt.Number,
  n1: Num(t, s1, x, r, a), n2: Num(t, s2, x, r, b), +du: R.is.num(x, r, su, i), +dw: R.is.num(x, r, sw, j),
  ks: @-c: Bool -> @q: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>} -> K1.P2(Vn.Of(i, u), Vn.Of(j, u)),
  -v: Cd.Val, e: {Nu.Pick.val(Nt.Rel.run(Nt.Rel.lt{}, a, b), D.K.num(i), D.K.num(j)) == Some{v} : Maybe<&2, Cd.Val>}, g: Big(v, x)) -> A.Makes(Dr.Pick.named(t, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u}), x, env, r, v):
  (d1, l1) = n1
  (d2, l2) = n2
  -t1 = Dr.Pick.named(t, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u})
  pick.use(Nt.Rel.run(Nt.Rel.lt{}, a, b), D.K.num(i), D.K.num(j), w => @g: Big(w, x) -> A.Makes(t1, x, env, r, w), v, e,
    c => k => g => K1.both(Vn.Of(i, u), Vn.Of(j, u), A.Makes(t1, x, env, r, choose(c, D.K.num(i), D.K.num(j))), ks(c, k), ki => kj => pick.ok(Dr.Rel.fold(Nt.Rel.lt{}, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2)), t, x, env, r, h, Nt.Rel.lt{}, s1, s2, su, sw, Dr.Sort.num{u}, a, b, c, d1, d2, k,
        rel.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), Nt.Rel.lt{}, a, b, c, k, l1, l2), choose(c, D.K.num(i), D.K.num(j)), choose.den(c, R.Cx.defs(x), r, su, sw, D.K.num(i), D.K.num(j), du, dw),
        choose.all(z => R.K.is_ctor(z), c, D.K.num(i), D.K.num(j), num.ctor(i), num.ctor(j)), choose.all(z => Ks.Val.is_clean(z), c, D.K.num(i), D.K.num(j), Vd.num.clean(i), Vd.num.clean(j)),
        By.bool(c, c2 => @g2: Big(choose(c2, D.K.num(i), D.K.num(j)), x) -> R.Sorted(Dr.Sort.num{u}, None{}, x, D.Rho.length(r), env, choose(c2, D.K.num(i), D.K.num(j))), g2 => (i, ({==}, (ki, (Unit{}, few.ok(i, x, D.Rho.length(r), g2))))), g2 => (j, ({==}, (kj, (Unit{}, few.ok(j, x, D.Rho.length(r), g2))))))(g),
        choose(Bool.not(c), D.K.num(i), D.K.num(j)), choose.den(Bool.not(c), R.Cx.defs(x), r, su, sw, D.K.num(i), D.K.num(j), du, dw))))(g)

# the second number is of the kind of the first one
def kind.two(+a: Nt.Number, +b: Nt.Number, +u: Nt.Num, +k: Vn.Of(a, u), -c: Bool, q: {Nt.Rel.run(Nt.Rel.lt{}, a, b) == Some{c} : Maybe<&2, Bool>}) -> Vn.Of(b, u):
  (%Vn.num.eq(Nt.Num.of(a), u, k) : Vn.Of(b, _); lt.kind(a, b, c, q))

# A quotient with its remainder
# -----------------------------

def num.term(z: Nt.Number) -> K1.Yes(Ks.Val.is_term(D.K.num(z))):
  match z:
    case Nt.Number.nat{0n}:
      {==}
    case Nt.Number.nat{1n+_}:
      {==}
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{+n, w}:
      match n:
        case 0n:
          {==}
        case 1n+_:
          match w:
            case WCon{_, _}:
              {==}

# a number looks the same once the result has a name
def prim.keeps(m: Maybe<&2, Fl.Val>, +t: Dr.Tab, +p: Nt.Prim, +s1: Dr.Sym, +s2: Dr.Sym, +s: Dr.Sym, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), -a: Nt.Number, n: Num(t, s, x, r, a)) ->
  Lit(Dr.Tab.look(Named.tab(Dr.Prim.named.of(m, t, p, s1, s2)), s), a):
  match m:
    case Some{_}:
      (_, l) = n
      l
    case None{}:
      (d, l) = n
      +e = {Dr.Ent{m, Dr.Node.prim{p, s1, s2}, Dr.Sort.num{Nt.Prim.num(p)}, m} : Dr.Ent}
      %Equal.sym(Dr.Look, Dr.Tab.look(Dr.Tab.add(t, e), s), Dr.Tab.look(t, s), look.old(s, t, e, x, env, r, h, D.K.num(a), d)) : Lit(_, a)
      l

def two.terms(+i: Nt.Number, +j: Nt.Number) -> K1.Yes(Ks.Val.are_terms(D.con.num(i, j))):
  %Equal.sym(Bool, Ks.Val.is_term(D.K.num(i)), True{}, num.term(i)) : K1.Yes(Bool.and(_, Bool.and(Ks.Val.is_term(D.K.num(j)), True{})))
  %Equal.sym(Bool, Ks.Val.is_term(D.K.num(j)), True{}, num.term(j)) : K1.Yes(Bool.and(_, True{}))
  {==}

# the pair, once the quotient i has the name q and the remainder j has a name
def pair.next(n2: Dr.Named, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +q: Dr.Sym, +i: Nt.Number, +j: Nt.Number, +dq: R.is.num(x, r, q, i), mk: A.Makes(n2, x, env, r, D.K.num(j))) ->
  A.Makes(Dr.Named.with(n2, z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z])), x, env, r, Nu.Pair.of(D.K.num(i), D.K.num(j))):
  match n2:
    case Dr.Named{+z, +t3}:
      (+p, b1) = mk
      (+g, b2) = b1
      +kd = R.Cx.defs(x)
      K1.both(R.TabOk(t3, x, env, p), R.Is(D.Sym.den(kd, p, z), D.K.num(j)), A.Makes(Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z]), x, env, r, Nu.Pair.of(D.K.num(i), D.K.num(j))), b2, tb => dz => makes.trans(Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z]), x, env, r, p, g, Nu.Pair.of(D.K.num(i), D.K.num(j)),
          Np.ctor.named(t3, x, env, p, tb, Nt.Name.tuple(), [q, z], D.con.num(i, j), (%Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, p, q), Some{D.K.num(i)}, T.sym.grow(kd, r, p, g, q, D.K.num(i), dq)) : R.Is(Cd.Atom.vals.con(_, Cd.Atom.vals.con(D.Sym.den(kd, p, z), Some{Cd.Val.nil{}})), D.con.num(i, j)); %Equal.sym(Maybe<&2, Cd.Val>, D.Sym.den(kd, p, z), Some{D.K.num(j)}, dz) : R.Is(Cd.Atom.vals.con(Some{D.K.num(i)}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), D.con.num(i, j)); {==}), two.terms(i, j), (%Equal.sym(Bool, Ks.Val.is_clean(D.K.num(i)), True{}, Vd.num.clean(i)) : K1.Yes(Bool.and(_, Bool.and(Ks.Val.is_clean(D.K.num(j)), True{}))); %Equal.sym(Bool, Ks.Val.is_clean(D.K.num(j)), True{}, Vd.num.clean(j)) : K1.Yes(Bool.and(_, True{})); {==}))))

def pair.use(m: Maybe<&2, Nt.Number>, n: Maybe<&2, Nt.Number>, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Pair.val(Nu.Num.val(m), Nu.Num.val(n)) == Some{v} : Maybe<&2, Cd.Val>},
  f: @+i: Nt.Number -> @+j: Nt.Number -> @+q1: {m == Some{i} : Maybe<&2, Nt.Number>} -> @+q2: {n == Some{j} : Maybe<&2, Nt.Number>} -> G(Nu.Pair.of(D.K.num(i), D.K.num(j)))) -> G(v):
  match m n:
    case Some{+i} Some{+j}:
      (%K1.some.inj(Cd.Val, Nu.Pair.of(D.K.num(i), D.K.num(j)), v, e) : G(_); f(i, j, {==}, {==}))
    case Some{_} None{}:
      K1.none.some(Cd.Val, G(v), v, e)
    case None{} _:
      K1.none.some(Cd.Val, G(v), v, e)

def divmod.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +n1: Num(t, s1, x, r, a), +n2: Num(t, s2, x, r, b), -v: Cd.Val,
  e: {Nu.Does.val(Fc.Does.divmod{}, a, b) == Some{v} : Maybe<&2, Cd.Val>}, g: Big(v, x)) -> A.Makes(Dr.Divmod.named(t, s1, s2), x, env, r, v):
  +t6: L.Hy = L.F{L.P{L.C{4n}, L.P{L.V{0n}, L.P{L.C{2n}, L.P{L.V{1n}, L.C{0n}}}}}, L.V{2n}}
  +t5: Nt.Prim = Nt.Prim.nat_div{}
  +t4: Nt.Prim = Nt.Prim.nat_mod{}
  +d1 = {num.den(t, s1, x, r, a, n1) : R.is.num(x, r, s1, a)}
  +d2 = {num.den(t, s2, x, r, b, n2) : R.is.num(x, r, s2, b)}
  +m = Dr.Prim.fold(t5, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2))
  pair.use(Nt.Prim.run(t5, a, b), Nt.Prim.run(t4, a, b), w => @+g: Big(w, x) -> A.Makes(Dr.Divmod.named(t, s1, s2), x, env, r, w), v, e,
    +i => +j => q1 => +q2 => g => (+t1 = Nu.Pair.of(D.K.num(i), D.K.num(j)); {\{Dr.Named: +q => +t2 => (+t7 = Dr.Prim.named(t2, t4, s1, s2); \{Tuple: +p => \{Tuple: +g3 => b2 => l12 => l22 => (+kd = R.Cx.defs(x); +v2 = t1; K1.both(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(kd, p, q), D.K.num(i)), A.Makes(Dr.Named.with(t7, z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z])), x, env, r, v2), b2, tb => dq => makes.trans(Dr.Named.with(t7, z => t3 => Dr.Ctor.named(t3, Nt.Name.tuple(), [q, z])), x, env, r, p, g3, v2, pair.next(t7, x, env, p, q, i, j, dq, prim.ok(Dr.Prim.fold(t4, Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2)), t2, x, env, p, tb, t4, s1, s2, a, b, j, T.sym.grow(kd, r, p, g3, s1, D.K.num(a), d1), T.sym.grow(kd, r, p, g3, s2, D.K.num(b), d2), q2, prim.fold(Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2), t4, a, b, j, q2, l12, l22), {\{Tuple: +n3 => \{Tuple: e3 => l2 => (n3, (e3, L.le([Wo.one(D.K.num(i)), Wo.one(D.K.num(j)), n3], [t6], L.V{1n}, L.V{2n}, (l2, {==})))); \{}}; \{}} : @h3: Big(t1, x) -> Big(D.K.num(j), x)}(g)))))); \{}}; \{}}); \{}} : @n12: Dr.Named -> @mk2: A.Makes(n12, x, env, r, D.K.num(i)) -> @l12: Lit(Dr.Tab.look(Named.tab(n12), s1), a) -> @l22: Lit(Dr.Tab.look(Named.tab(n12), s2), b) -> A.Makes(Dr.Named.with(n12, q3 => t22 => Dr.Named.with(Dr.Prim.named(t22, t4, s1, s2), z2 => t32 => Dr.Ctor.named(t32, Nt.Name.tuple(), [q3, z2]))), x, env, r, t1)}(Dr.Prim.named.of(m, t, t5, s1, s2), prim.ok(m, t, x, env, r, h, t5, s1, s2, a, b, i, d1, d2, q1, prim.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), t5, a, b, i, q1, num.lit(t, s1, x, r, a, n1), num.lit(t, s2, x, r, b, n2)), {\{Tuple: +n => \{Tuple: e2 => l => (n, (e2, L.le([Wo.one(D.K.num(i)), Wo.one(D.K.num(j)), n], [t6], L.V{0n}, L.V{2n}, (l, {==})))); \{}}; \{}} : @h2: Big(t1, x) -> Big(D.K.num(i), x)}(g)), prim.keeps(m, t, t5, s1, s2, s1, x, env, r, h, a, n1), prim.keeps(m, t, t5, s1, s2, s2, x, env, r, h, b, n2))))(g)

# All operations
# --------------

def num.use(m: Maybe<&2, Nt.Number>, -G: Cd.Val -> Type, -v: Cd.Val, e: {Nu.Num.val(m) == Some{v} : Maybe<&2, Cd.Val>}, f: @+z: Nt.Number -> @+q: {m == Some{z} : Maybe<&2, Nt.Number>} -> G(D.K.num(z))) -> G(v):
  match m:
    case Some{+z}:
      (%K1.some.inj(Cd.Val, D.K.num(z), v, e) : G(_); f(z, {==}))
    case None{}:
      K1.none.some(Cd.Val, G(v), v, e)

# LEMMA: the name that Drive gives for the operation d stands for its value v
def does.ok(d: Fc.Does, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +u: Nt.Num, +s1: Dr.Sym, +s2: Dr.Sym, +a: Nt.Number, +b: Nt.Number, +n1: Num(t, s1, x, r, a), +n2: Num(t, s2, x, r, b), +k: Vn.Of(a, u), +v: Cd.Val,
  e: {Nu.Does.val(d, a, b) == Some{v} : Maybe<&2, Cd.Val>}, g: Big(v, x)) -> A.Makes(Dr.Does.named(d, t, u, s1, s2), x, env, r, v):
  match d:
    case Fc.Does.prim{+p}:
      num.use(Nt.Prim.run(p, a, b), w => @g: Big(w, x) -> A.Makes(Dr.Prim.named(t, p, s1, s2), x, env, r, w), v, e,
        z => q => g => prim.ok(Dr.Prim.fold(p, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2)), t, x, env, r, h, p, s1, s2, a, b, z, num.den(t, s1, x, r, a, n1), num.den(t, s2, x, r, b, n2), q,
          prim.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), p, a, b, z, q, num.lit(t, s1, x, r, a, n1), num.lit(t, s2, x, r, b, n2)), g))(g)
    case Fc.Does.rel{+q, False{}, +neg}:
      rel.dir(t, x, env, r, h, q, neg, s1, s2, a, b, n1, n2, v, e)
    case Fc.Does.rel{+q, True{}, +neg}:
      rel.dir(t, x, env, r, h, q, neg, s2, s1, b, a, n2, n1, v, e)
    case Fc.Does.cmp{}:
      +t4: Dr.Sort = Dr.Sort.data{}
      +t3 = Nu.Name.val(Nt.Name.lt())
      +kd = R.Cx.defs(x)
      +eq = Dr.Sym.name(Nt.Name.eq())
      +gt = Dr.Sym.name(Nt.Name.gt())
      +u2 = Nu.Name.val(Nt.Name.eq())
      +w3 = Nu.Name.val(Nt.Name.gt())
      +m = Dr.Rel.fold(Nt.Rel.eq{}, Dr.Tab.look(t, s1), Dr.Tab.look(t, s2))
      +d1 = {num.den(t, s1, x, r, a, n1) : R.Is(D.Sym.den(kd, r, s1), D.K.num(a))}
      +d2 = {num.den(t, s2, x, r, b, n2) : R.Is(D.Sym.den(kd, r, s2), D.K.num(b))}
      less.use(Nt.Rel.run(Nt.Rel.eq{}, a, b), Nt.Rel.run(Nt.Rel.lt{}, a, b), u2, w3, z4 => A.Makes(Dr.Cmp.named(t, s1, s2), x, env, r, z4), v, e, +c3 => q3 => +c2 => +q2 => (+t1 = choose(c3, u2, w3); {\{Dr.Named: +z2 => +t2 => \{Tuple: +p2 => \{Tuple: +g2 => q22 => l12 => l22 => (+kd2 = R.Cx.defs(x); +lt = Dr.Sym.name(Nt.Name.lt()); +t5 = Dr.Pick.named(t2, Nt.Rel.lt{}, s1, s2, lt, z2, t4); +v2 = choose(c2, t3, t1); K1.both(R.TabOk(t2, x, env, p2), R.Is(D.Sym.den(kd2, p2, z2), t1), A.Makes(t5, x, env, r, v2), q22, tb => dz => makes.trans(t5, x, env, r, p2, g2, v2, pick.ok(Dr.Rel.fold(Nt.Rel.lt{}, Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2)), t2, x, env, p2, tb, Nt.Rel.lt{}, s1, s2, lt, z2, t4, a, b, c2, T.sym.grow(kd2, r, p2, g2, s1, D.K.num(a), d1), T.sym.grow(kd2, r, p2, g2, s2, D.K.num(b), d2), q2, rel.fold(Dr.Tab.look(t2, s1), Dr.Tab.look(t2, s2), Nt.Rel.lt{}, a, b, c2, q2, l12, l22), v2, choose.den(c2, kd2, p2, lt, z2, t3, t1, {==}, dz), choose.all(w2 => R.K.is_ctor(w2), c2, t3, t1, {==}, choose.all(z4 => R.K.is_ctor(z4), c3, u2, w3, {==}, {==})), choose.all(w2 => Ks.Val.is_clean(w2), c2, t3, t1, {==}, choose.all(z4 => Ks.Val.is_clean(z4), c3, u2, w3, {==}, {==})), choose.all(w2 => Cd.Val.is_data(w2), c2, t3, t1, {==}, choose.all(z4 => Cd.Val.is_data(z4), c3, u2, w3, {==}, {==})), choose(Bool.not(c2), t3, t1), choose.den(Bool.not(c2), kd2, p2, lt, z2, t3, t1, {==}, dz))))); \{}}; \{}}; \{}} : @n12: Dr.Named -> @mk2: A.Makes(n12, x, env, r, t1) -> @l12: Lit(Dr.Tab.look(Named.tab(n12), s1), a) -> @l22: Lit(Dr.Tab.look(Named.tab(n12), s2), b) -> A.Makes(Dr.Named.with(n12, z3 => t22 => Dr.Pick.named(t22, Nt.Rel.lt{}, s1, s2, Dr.Sym.name(Nt.Name.lt()), z3, t4)), x, env, r, choose(c2, t3, t1))}(Dr.Pick.named.of(m, t, Nt.Rel.eq{}, s1, s2, eq, gt, t4), pick.ok(m, t, x, env, r, h, Nt.Rel.eq{}, s1, s2, eq, gt, t4, a, b, c3, d1, d2, q3, rel.fold(Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), Nt.Rel.eq{}, a, b, c3, q3, num.lit(t, s1, x, r, a, n1), num.lit(t, s2, x, r, b, n2)), t1, choose.den(c3, kd, r, eq, gt, u2, w3, {==}, {==}), choose.all(z4 => R.K.is_ctor(z4), c3, u2, w3, {==}, {==}), choose.all(z4 => Ks.Val.is_clean(z4), c3, u2, w3, {==}, {==}), choose.all(z4 => Cd.Val.is_data(z4), c3, u2, w3, {==}, {==}), choose(Bool.not(c3), u2, w3), choose.den(Bool.not(c3), kd, r, eq, gt, u2, w3, {==}, {==})), pick.keeps(m, t, Nt.Rel.eq{}, s1, s2, eq, gt, t4, s1, x, env, r, h, a, n1), pick.keeps(m, t, Nt.Rel.eq{}, s1, s2, eq, gt, t4, s2, x, env, r, h, b, n2))))
    case Fc.Does.zero{}:
      rel.dir(t, x, env, r, h, Nt.Rel.eq{}, False{}, s1, Dr.Sym.imm{Fl.Val.u32{0}}, a, Nt.Number.u32{0}, n1, ({==}, {==}), v, e)
    case Fc.Does.max{}:
      most.ok(t, x, env, r, h, u, s1, s2, s2, s1, a, b, b, a, n1, n2, num.den(t, s2, x, r, b, n2), num.den(t, s1, x, r, a, n1), c => q => (kind.two(a, b, u, k, c, q), k), v, e, g)
    case Fc.Does.min{}:
      most.ok(t, x, env, r, h, u, s1, s2, s1, s2, a, b, a, b, n1, n2, num.den(t, s1, x, r, a, n1), num.den(t, s2, x, r, b, n2), c => q => (k, kind.two(a, b, u, k, c, q)), v, e, g)
    case Fc.Does.divmod{}:
      divmod.ok(t, x, env, r, h, s1, s2, a, b, n1, n2, v, e, g)
