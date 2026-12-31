# Drive: the values of Flow and those of K have the same parts
# =============================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_num.bend as N
import ./val_fields.bend as F
import ../../../Shared/proofs/nums.bend as Nu

# Lists and terms
# ---------------

def nat.term(n: Nat) -> R.True(Ks.Val.is_term(D.K.nat(n))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.term(n: Nat, w: Word(n)) -> R.True(Ks.Val.is_term(D.K.word(n, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

# a function or a thunk of Flow, taken apart
def fun.parts(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: S.Is(E, Fl.Val.fun{f, vs}, x),
  g: @+ys: Cd.Val -> @+a: S.Is(E, vs, ys) -> @+d: Bool -> @+c: Cd.Code -> @+xs: Cd.Val -> @+z: K.Room(ys, Cd.Val.fun{d, c, xs}) -> G(Cd.Val.fun{d, c, xs}),
  p: @+ys: Cd.Val -> @+a: S.Is(E, vs, ys) -> @+k: List<&2, Word(8n)> -> @+e: Bool -> @+xs: Cd.Val -> @+z: K.Room(ys, Cd.Val.pap{k, e, xs}) -> G(Cd.Val.pap{k, e, xs})) -> G(x):
  K.fun.use(D.Spec.at(E, f), D.Env.defs(E), D.Fn.gets(E, f), vs, D.Val.den(E, vs), G, x, h, g, p)

def exp.parts(+E: D.Env, +f: Nt.Fn, +vs: Fl.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: S.Is(E, Fl.Val.exp{f, vs}, x),
  g: @+ys: Cd.Val -> @+a: S.Is(E, vs, ys) -> @+c: Cd.Code -> @+xs: Cd.Val -> @+z: K.Room(ys, Cd.Val.exp{c, xs}) -> G(Cd.Val.exp{c, xs})) -> G(x):
  K.exp.use(D.Spec.at(E, f), D.Env.defs(E), D.Fn.gets(E, f), vs, D.Val.den(E, vs), G, x, h, g)

def term.of(v: Fl.Val, +E: D.Env, -x: Cd.Val, h: S.Is(E, v, x)) -> {Fl.Val.is_term(v) == Ks.Val.is_term(x) : Bool}:
  match v:
    case Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, {==})
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, {==})
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, {==})
    case Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, ys => i => t => {==})
    case Fl.Val.nat{+n}:
      K.is.use(D.K.nat(n), z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, Equal.sym(Bool, Ks.Val.is_term(D.K.nat(n)), True{}, nat.term(n)))
    case Fl.Val.u32{U32{+w}}:
      K.is.use(D.K.u32(U32{w}), z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, {==})
    case Fl.Val.word{+n, +w}:
      K.is.use(D.K.word(n, w), z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, Equal.sym(Bool, Ks.Val.is_term(D.K.word(n, w)), True{}, word.term(n, w)))
    case Fl.Val.odd{_}:
      K.no.use({False{} == Ks.Val.is_term(x) : Bool}, x, h)
    case Fl.Val.fun{+f, +vs}:
      fun.parts(E, f, vs, z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      exp.parts(E, f, vs, z => {True{} == Ks.Val.is_term(z) : Bool}, x, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => {False{} == Ks.Val.is_term(z) : Bool}, x, h, {==})
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {False{} == Ks.Val.is_term(z) : Bool}, x, h, y => z => i => j => {==})

def S.val.term(E, v, x, h):
  term.of(v, E, x, h)

# only nil{} and con{} stand for lists
def no.list(-G: Type, v: Fl.Val, +E: D.Env, +x: Cd.Val, h: S.Is(E, v, x), t: R.True(Ks.Val.are_terms(x)), e: R.True(Fl.Val.is_term(v))) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Fl.Val.is_term(v), False{}, Equal.sym(Bool, Fl.Val.is_term(v), True{}, e),
    Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(x), False{}, term.of(v, E, x, h), K.terms.list(x, t))))

# Data
# ----

# in: v is a list of fields, which are pairs in K
def Same(in: Bool, -v: Fl.Val, -x: Cd.Val) -> Data:
  match in:
    case False{}:
      {Fl.Val.is_data.go(v, False{}) == Cd.Val.is_data(x) : Bool}
    case True{}:
      {Fl.Val.is_data.go(v, True{}) == Cd.Val.is_data(D.K.row(x)) : Bool}

def Fields(in: Bool, -x: Cd.Val) -> Data:
  match in:
    case False{}:
      Unit
    case True{}:
      R.True(Ks.Val.are_terms(x))

def data.go(+v: Fl.Val, in: Bool, +E: D.Env, +x: Cd.Val, +h: S.Is(E, v, x), +t: Fields(in, x)) -> Same(in, v, x):
  match v in:
    case Fl.Val.lab{+k} False{}:
      K.is.use(Cd.Val.lab{k}, z => {True{} == Cd.Val.is_data(z) : Bool}, x, h, {==})
    case Fl.Val.rfl{} False{}:
      K.is.use(Cd.Val.rfl{}, z => {True{} == Cd.Val.is_data(z) : Bool}, x, h, {==})
    case Fl.Val.opq{} False{}:
      K.is.use(Cd.Val.opq{}, z => {False{} == Cd.Val.is_data(z) : Bool}, x, h, {==})
    case Fl.Val.tup{+q, +a, +b} False{}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => Same(False{}, Fl.Val.tup{q, a, b}, z), x, h, y => z => i => j => t2 =>
        (%data.go(a, False{}, E, y, i, Unit{}) : {Bool.and(Bool.or(Cd.Quan.is_dead(q), Fl.Val.is_data.go(a, False{})), Fl.Val.is_data.go(b, False{})) == Bool.and(Bool.or(Cd.Quan.is_dead(q), _), Cd.Val.is_data(z)) : Bool};
          (%data.go(b, False{}, E, z, j, Unit{}) : {Bool.and(Bool.or(Cd.Quan.is_dead(q), Fl.Val.is_data.go(a, False{})), Fl.Val.is_data.go(b, False{})) == Bool.and(Bool.or(Cd.Quan.is_dead(q), Fl.Val.is_data.go(a, False{})), _) : Bool};
            {==} : {Bool.and(Bool.or(Cd.Quan.is_dead(q), Fl.Val.is_data.go(a, False{})), Fl.Val.is_data.go(b, False{})) == Bool.and(Bool.or(Cd.Quan.is_dead(q), Fl.Val.is_data.go(a, False{})), Cd.Val.is_data(z)) : Bool})
          : Same(False{}, Fl.Val.tup{q, a, b}, Cd.Val.tup{q, y, z})))
    case Fl.Val.ctor{+k, +vs} False{}:
      K.ctor.use(k, D.Val.den(E, vs), z => Same(False{}, Fl.Val.ctor{k, vs}, z), x, h, ys => i => t2 => data.go(vs, True{}, E, ys, i, t2))
    case Fl.Val.nat{+n} False{}:
      K.is.use(D.K.nat(n), z => {True{} == Cd.Val.is_data(z) : Bool}, x, h, Equal.sym(Bool, Cd.Val.is_data(D.K.nat(n)), True{}, N.nat.data(n)))
    case Fl.Val.u32{+w} False{}:
      K.is.use(D.K.u32(w), z => {True{} == Cd.Val.is_data(z) : Bool}, x, h, Equal.sym(Bool, Cd.Val.is_data(D.K.u32(w)), True{}, S.num.data(Nt.Number.u32{w})))
    case Fl.Val.word{+n, +w} False{}:
      K.is.use(D.K.word(n, w), z => {True{} == Cd.Val.is_data(z) : Bool}, x, h, Equal.sym(Bool, Cd.Val.is_data(D.K.word(n, w)), True{}, N.word.data(n, w)))
    case Fl.Val.odd{_} False{}:
      K.no.use({False{} == Cd.Val.is_data(x) : Bool}, x, h)
    case Fl.Val.fun{+f, +vs} False{}:
      fun.parts(E, f, vs, z => {False{} == Cd.Val.is_data(z) : Bool}, x, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs} False{}:
      exp.parts(E, f, vs, z => {False{} == Cd.Val.is_data(z) : Bool}, x, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{} False{}:
      K.is.use(Cd.Val.nil{}, z => {False{} == Cd.Val.is_data(z) : Bool}, x, h, {==})
    case Fl.Val.con{+a, +b} False{}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {False{} == Cd.Val.is_data(z) : Bool}, x, h, y => z => i => j => {==})
    case Fl.Val.nil{} True{}:
      K.is.use(Cd.Val.nil{}, z => {True{} == Cd.Val.is_data(D.K.row(z)) : Bool}, x, h, {==})
    case Fl.Val.con{+a, +b} True{}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => @+t: Fields(True{}, z) -> Same(True{}, Fl.Val.con{a, b}, z), x, h, y => z => i => j => t2 =>
        (%data.go(a, False{}, E, y, i, Unit{}) : {Bool.and(Fl.Val.is_data.go(a, False{}), Fl.Val.is_data.go(b, True{})) == Bool.and(_, Cd.Val.is_data(D.K.row(z))) : Bool};
          (%data.go(b, True{}, E, z, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), t2)) : {Bool.and(Fl.Val.is_data.go(a, False{}), Fl.Val.is_data.go(b, True{})) == Bool.and(Fl.Val.is_data.go(a, False{}), _) : Bool};
            {==} : {Bool.and(Fl.Val.is_data.go(a, False{}), Fl.Val.is_data.go(b, True{})) == Bool.and(Fl.Val.is_data.go(a, False{}), Cd.Val.is_data(D.K.row(z))) : Bool})
          : Same(True{}, Fl.Val.con{a, b}, Cd.Val.con{y, z})))(t)
    case Fl.Val.odd{_} True{}:
      K.no.use({False{} == Cd.Val.is_data(D.K.row(x)) : Bool}, x, h)
    case Fl.Val.lab{_} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.rfl{} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.opq{} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.tup{_, _, _} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.ctor{_, _} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.nat{_} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.u32{_} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.word{_, _} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.fun{_, _} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})
    case Fl.Val.exp{_, _} True{}:
      no.list(Same(True{}, v, x), v, E, x, h, t, {==})

def S.val.data(E, v, x, h):
  data.go(v, False{}, E, x, h, Unit{})

# Values of terms
# ---------------

def nat.clean(n: Nat) -> R.True(Ks.Val.is_clean(D.K.nat(n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.and.i(Ks.Val.is_clean(D.K.nat(p)), True{}, nat.clean(p), {==})

def word.clean(n: Nat, w: Word(n)) -> R.True(Ks.Val.is_clean(D.K.word(n, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{b, +t}:
      K.and.i(Ks.Val.is_clean(D.K.word(p, t)), True{}, word.clean(p, t), {==})

def num.clean(z: Nt.Number) -> R.True(Ks.Val.is_clean(D.K.num(z))):
  match z:
    case Nt.Number.nat{n}:
      nat.clean(n)
    case Nt.Number.u32{U32{+w}}:
      K.and.i(Ks.Val.is_clean(D.K.word(Nu.n32(), w)), True{}, word.clean(Nu.n32(), w), {==})
    case Nt.Number.word{+n, w}:
      word.clean(n, w)

# in: x is a list of fields, which are pairs
def Clean(in: Bool, -x: Cd.Val) -> Data:
  match in:
    case False{}:
      R.True(Ks.Val.is_clean(x))
    case True{}:
      R.True(Ks.Val.is_clean(D.K.row(x)))

def Terms(in: Bool, -x: Cd.Val) -> Data:
  match in:
    case False{}:
      R.True(Ks.Val.is_term(x))
    case True{}:
      R.True(Ks.Val.are_terms(x))

def clean.go(+v: Fl.Val, in: Bool, +E: D.Env, +x: Cd.Val, +h: S.Is(E, v, x), +t: Terms(in, x)) -> Clean(in, x):
  match v in:
    case Fl.Val.lab{+k} False{}:
      K.is.use(Cd.Val.lab{k}, z => Clean(False{}, z), x, h, {==})
    case Fl.Val.rfl{} False{}:
      K.is.use(Cd.Val.rfl{}, z => Clean(False{}, z), x, h, {==})
    case Fl.Val.opq{} False{}:
      K.is.use(Cd.Val.opq{}, z => Clean(False{}, z), x, h, {==})
    case Fl.Val.tup{+q, +a, +b} False{}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => Clean(False{}, z), x, h, +y => +z => i => j => +t2 =>
        K.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(z), clean.go(a, False{}, E, y, i, K.and.l(Ks.Val.is_term(y), Ks.Val.is_term(z), t2)), clean.go(b, False{}, E, z, j, K.and.r(Ks.Val.is_term(y), Ks.Val.is_term(z), t2))))
    case Fl.Val.ctor{+k, +vs} False{}:
      K.ctor.use(k, D.Val.den(E, vs), z => Clean(False{}, z), x, h, ys => i => t2 => clean.go(vs, True{}, E, ys, i, t2))
    case Fl.Val.nat{+n} False{}:
      K.is.use(D.K.nat(n), z => Clean(False{}, z), x, h, nat.clean(n))
    case Fl.Val.u32{+w} False{}:
      K.is.use(D.K.u32(w), z => Clean(False{}, z), x, h, num.clean(Nt.Number.u32{w}))
    case Fl.Val.word{+n, +w} False{}:
      K.is.use(D.K.word(n, w), z => Clean(False{}, z), x, h, word.clean(n, w))
    case Fl.Val.odd{_} False{}:
      K.no.use(Clean(False{}, x), x, h)
    case Fl.Val.fun{+f, +vs} False{}:
      fun.parts(E, f, vs, z => Clean(False{}, z), x, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs} False{}:
      exp.parts(E, f, vs, z => Clean(False{}, z), x, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{} False{}:
      K.is.use(Cd.Val.nil{}, z => @+t: Terms(False{}, z) -> Clean(False{}, z), x, h, t => t)(t)
    case Fl.Val.con{+a, +b} False{}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => @+t: Terms(False{}, z) -> Clean(False{}, z), x, h, y => z => i => j => t => t)(t)
    case Fl.Val.nil{} True{}:
      K.is.use(Cd.Val.nil{}, z => Clean(True{}, z), x, h, {==})
    case Fl.Val.con{+a, +b} True{}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => @+t: Terms(True{}, z) -> Clean(True{}, z), x, h, +y => +z => i => j => +t2 =>
        K.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(z)), clean.go(a, False{}, E, y, i, K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), t2)),
          clean.go(b, True{}, E, z, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), t2))))(t)
    case Fl.Val.odd{_} True{}:
      K.no.use(Clean(True{}, x), x, h)
    case Fl.Val.lab{_} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.rfl{} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.opq{} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.tup{_, _, _} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.ctor{_, _} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.nat{_} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.u32{_} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.word{_, _} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.fun{_, _} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})
    case Fl.Val.exp{_, _} True{}:
      no.list(Clean(True{}, x), v, E, x, h, t, {==})

def S.val.clean(E, v, x, h, t):
  clean.go(v, False{}, E, x, h, t)
