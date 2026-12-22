# Drive: what each operation gives
# ================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./val_pack.bend as P
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_op.bend as O

# Atoms
# -----

# the value of a term is at the atom a
def atom.term(+a: Fl.Atom, +env: Fl.Val, +E: D.Env, +w: Fl.Val, +y: Cd.Val, e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, w), y), t: R.True(Ks.Val.is_term(y))) -> R.True(Fl.Atom.is_term(env, a)):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{w}, e) : R.True(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})))
  Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(y), True{}, V.val.term(E, w, y, d), t)

def spread.of(m: Maybe<&2, Fl.Val>, k: Maybe<&2, Fl.Val>, +a: Fl.Atom, +bs: List<&2, Fl.Atom>, +E: D.Env, -env: Fl.Val, -ys: Cd.Val, +vs: Fl.Val, em: {Fl.Atom.val(env, a) == m : Maybe<&2, Fl.Val>}, ek: {Fl.Atom.vals(env, bs) == k : Maybe<&2, Fl.Val>},
  e: {Fl.Atom.vals.con(m, k) == Some{vs} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, vs), ys), -G: Cd.Val -> Type,
  f: @+y: Cd.Val -> @+zs: Cd.Val -> @+w: Fl.Val -> @+e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, w), y) -> @+r: O.Spread(bs, E, env, zs) -> G(Cd.Val.con{y, zs})) -> G(ys):
  match m k:
    case Some{+w} Some{+us}:
      K.con.use(D.Val.den(E, w), D.Val.den(E, us), G, ys, (%Equal.sym(Fl.Val, Fl.Val.con{w, us}, vs, K.some.inj(Fl.Val, Fl.Val.con{w, us}, vs, e)) : R.Is(D.Val.den(E, _), ys); d), y => zs => a1 => b1 => f(y, zs, w, em, a1, (us, (ek, b1))))
    case Some{+w} None{}:
      K.none.some(Fl.Val, G(ys), vs, e)
    case None{} +k0:
      K.none.some(Fl.Val, G(ys), vs, e)

# the values ys at the atoms a and bs, one by one
def spread.con(+a: Fl.Atom, +bs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, -ys: Cd.Val, h: O.Spread(Con{a, bs}, E, env, ys), -G: Cd.Val -> Type,
  f: @+y: Cd.Val -> @+zs: Cd.Val -> @+w: Fl.Val -> @+e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, w), y) -> @+r: O.Spread(bs, E, env, zs) -> G(Cd.Val.con{y, zs})) -> G(ys):
  match h:
    case (+vs, (e, d)):
      spread.of(Fl.Atom.val(env, a), Fl.Atom.vals(env, bs), a, bs, E, env, ys, vs, {==}, {==}, e, d, G, f)

def atoms.terms(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +ys: Cd.Val, h: O.Spread(as, E, env, ys), t: R.True(Ks.Val.are_terms(ys))) -> R.True(Fl.Atoms.are_terms(env, as)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +bs}:
      spread.con(a, bs, E, env, ys, h, z => @t2: R.True(Ks.Val.are_terms(z)) -> R.True(Fl.Atoms.are_terms(env, Con{a, bs})), y => zs => w => e => d => r => +t2 =>
        K.and.i(Fl.Atom.is_term(env, a), Fl.Atoms.are_terms(env, bs), atom.term(a, env, E, w, y, e, d, K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t2)), atoms.terms(bs, E, env, zs, r, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t2))))(t)

# a number is at the atom a, stored as one
def Num.at(-a: Fl.Atom, -env: Fl.Val, -z: Nt.Number) -> Data:
  {Fl.Atom.val(env, a) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}

def second.fine(two: Bool, +env: Fl.Val, +a: Fl.Atom, +z: Nt.Number, h: Num.at(a, env, z)) -> R.True(Fl.Second.is_fine(two, env, a)):
  match two:
    case True{}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Number.val(z)}, h) : R.True(Maybe.is_some(&2, Nt.Number, Fl.Val.number(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))))
      %Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(Fl.Number.val(z)), Some{z}, Vn.num.number(z)) : R.True(Maybe.is_some(&2, Nt.Number, _))
      {==}
    case False{}:
      {==}

# Pairs and constructors
# ----------------------

def tup.two(+q: Bk.Quan, +a: Dr.Sym, +b: Dr.Sym, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +c: Fl.Atom, +as: List<&2, Fl.Atom>, +y: Cd.Val, +z: Cd.Val, +w: Fl.Val, +ew: {Fl.Atom.val(env, c) == Some{w} : Maybe<&2, Fl.Val>}, +dw: R.Is(D.Val.den(R.Cx.env(x), w), y),
  h: O.Cons(as, R.Cx.env(x), env, z, Cd.Val.nil{}), +ty: R.True(Ks.Val.is_term(y)), +tz: R.True(Ks.Val.is_term(z)), st: @w: Fl.Val -> O.Stores(so, Cd.Val.tup{q, y, z}, w)) -> O.Does(Dr.Tup.op(q, Con{c, as}), Dr.Node.tup{q, a, b}, so, x, env, Cd.Val.tup{q, y, z}):
  match h:
    case (+d, (+bs, (+u, (e1, (+eu, (+du, _)))))):
      %Equal.sym(List<&2, Fl.Atom>, as, Con{d, bs}, e1) : O.Does(Dr.Tup.op(q, Con{c, _}), Dr.Node.tup{q, a, b}, so, x, env, Cd.Val.tup{q, y, z})
      (Fl.Val.tup{q, w, u}, (K.and.i(Fl.Atom.is_term(env, c), Fl.Atom.is_term(env, d), atom.term(c, env, R.Cx.env(x), w, y, ew, dw, ty), atom.term(d, env, R.Cx.env(x), u, z, eu, du, tz)),
        ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, c), Some{w}, ew) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, v => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(env, d), v2 => Some{Fl.Val.tup{q, v, v2}})) == Some{Fl.Val.tup{q, w, u}} : Maybe<&2, Fl.Val>};
          (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, d), Some{u}, eu) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, v2 => Some{Fl.Val.tup{q, w, v2}}) == Some{Fl.Val.tup{q, w, u}} : Maybe<&2, Fl.Val>}; {==})),
          (K.pair.mk(q, D.Val.den(R.Cx.env(x), w), D.Val.den(R.Cx.env(x), u), y, z, dw, du, K.and.i(Ks.Val.is_term(y), Ks.Val.is_term(z), ty, tz)), (st(Fl.Val.tup{q, w, u}), (Unit{}, O.ever.none(x)))))))

def tup.one(+q: Bk.Quan, +a: Dr.Sym, +b: Dr.Sym, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +as: List<&2, Fl.Atom>, +y: Cd.Val, +z: Cd.Val, h: O.Cons(as, R.Cx.env(x), env, y, Cd.Val.con{z, Cd.Val.nil{}}), ty: R.True(Ks.Val.is_term(y)), tz: R.True(Ks.Val.is_term(z)),
  st: @w: Fl.Val -> O.Stores(so, Cd.Val.tup{q, y, z}, w)) -> O.Does(Dr.Tup.op(q, as), Dr.Node.tup{q, a, b}, so, x, env, Cd.Val.tup{q, y, z}):
  match h:
    case (+c, (+bs, (+w, (e1, (ew, (dw, r)))))):
      %Equal.sym(List<&2, Fl.Atom>, as, Con{c, bs}, e1) : O.Does(Dr.Tup.op(q, _), Dr.Node.tup{q, a, b}, so, x, env, Cd.Val.tup{q, y, z})
      tup.two(q, a, b, so, x, env, c, bs, y, z, w, ew, dw, O.atoms.con(bs, R.Cx.env(x), env, z, Cd.Val.nil{}, r), ty, tz, st)

# the pair of the values y and z
def does.tup(+q: Bk.Quan, +a: Dr.Sym, +b: Dr.Sym, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +as: List<&2, Fl.Atom>, +y: Cd.Val, +z: Cd.Val, h: O.Spread(as, R.Cx.env(x), env, Cd.Val.con{y, Cd.Val.con{z, Cd.Val.nil{}}}), ty: R.True(Ks.Val.is_term(y)), tz: R.True(Ks.Val.is_term(z)),
  st: @w: Fl.Val -> O.Stores(so, Cd.Val.tup{q, y, z}, w)) -> O.Does(Dr.Tup.op(q, as), Dr.Node.tup{q, a, b}, so, x, env, Cd.Val.tup{q, y, z}):
  tup.one(q, a, b, so, x, env, as, y, z, O.atoms.con(as, R.Cx.env(x), env, y, Cd.Val.con{z, Cd.Val.nil{}}, h), ty, tz, st)

# the constructor k of the values vs
def does.ctor(+k: List<&2, Word(8n)>, +nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +as: List<&2, Fl.Atom>, +ys: Cd.Val, +vs: Fl.Val, +e: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, +d: R.Is(D.Val.den(R.Cx.env(x), vs), ys), +t: R.True(Ks.Val.are_terms(ys)),
  st: O.Stores(so, D.K.ctor(k, ys), Fl.Val.pack(k, vs)), pk: O.Picks(nd, Fl.Val.pack(k, vs))) -> O.Does(Fl.Op.ctor{k, as}, nd, so, x, env, D.K.ctor(k, ys)):
  (Fl.Val.pack(k, vs), (atoms.terms(as, R.Cx.env(x), env, ys, (vs, (e, d)), t),
    ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, us => Fl.Val.pack(k, us), _) == Some{Fl.Val.pack(k, vs)} : Maybe<&2, Fl.Val>}; {==}),
      (V.val.pack(R.Cx.env(x), k, vs, ys, d, t), (st, (pk, O.ever.none(x)))))))

# Arithmetic
# ----------

def num.words(z: Nt.Number, +x: R.Cx, +i: Nat, +m: Nat, f: R.Few(z, x, i), l: R.True(Nat.is_lt(i, m)), sh: {Nt.Nat.fits(Nat.double(m)) == True{} : Bool}) -> R.Ever(x, Fs.Val.words(Fl.Number.val(z), False{})):
  match z:
    case Nt.Number.nat{+n}:
      O.ever.nat(n, x, i, m, f, l, sh)
    case Nt.Number.u32{_}:
      O.ever.none(x)
    case Nt.Number.word{_, _}:
      O.ever.none(x)

def prim.is(+p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +env: Fl.Val, +za: Nt.Number, +zb: Nt.Number, +z: Nt.Number, ha: Num.at(a, env, za), hb: Num.at(b, env, zb), e: {Nt.Prim.run(p, za, zb) == Some{z} : Maybe<&2, Nt.Number>}) ->
  {Fl.Op.run(Fl.Op.prim{p, a, b}, env) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Number.val(za)}, ha) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, v => Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Atom.val(env, b), w => Fl.Prim.run(p, v, w))) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{Fl.Number.val(zb)}, hb) : {Maybe.bind(&2, Fl.Val, Fl.Val, _, w => Fl.Prim.run(p, Fl.Number.val(za), w)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}
  Vn.prim.gives(p, za, zb, z, e)

# the number z that p gives for the numbers at a and b
def does.prim(+p: Nt.Prim, +a: Fl.Atom, +b: Fl.Atom, +nd: Dr.Node, +t: Nt.Num, +x: R.Cx, +i: Nat, +m: Nat, +env: Fl.Val, +za: Nt.Number, +zb: Nt.Number, +z: Nt.Number, -v: Cd.Val, ha: Num.at(a, env, za), +hb: Num.at(b, env, zb), e: {Nt.Prim.run(p, za, zb) == Some{z} : Maybe<&2, Nt.Number>},
  +ev: {v == D.K.num(z) : Cd.Val}, f: R.Few(z, x, i), l: R.True(Nat.is_lt(i, m)), sh: {Nt.Nat.fits(Nat.double(m)) == True{} : Bool}, pk: O.Picks(nd, Fl.Number.val(z))) -> O.Does(Fl.Op.prim{p, a, b}, nd, Dr.Sort.num{t}, x, env, v):
  +r = {prim.is(p, a, b, env, za, zb, z, ha, hb, e) : {Fl.Op.run(Fl.Op.prim{p, a, b}, env) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}}
  (Fl.Number.val(z), (second.fine(Nt.Prim.is_two(p), env, b, zb, hb), (r, ((%Equal.sym(Cd.Val, v, D.K.num(z), ev) : R.Is(D.Val.den(R.Cx.env(x), Fl.Number.val(z)), _); V.val.number(R.Cx.env(x), z)), ((z, (ev, {==})), (pk,
    (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Op.run(Fl.Op.prim{p, a, b}, env), Some{Fl.Number.val(z)}, r) : R.Ever(x, Fs.Maybe.words(_, False{})); num.words(z, x, i, m, f, l, sh))))))))

# Picks
# -----

def rel.is(+o: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +env: Fl.Val, +za: Nt.Number, +zb: Nt.Number, +c: Bool, ha: Num.at(a, env, za), hb: Num.at(b, env, zb), e: {Nt.Rel.run(o, za, zb) == Some{c} : Maybe<&2, Bool>}) ->
  {Fl.Rel.maybe(o, Fl.Atom.val(env, a), Fl.Atom.val(env, b)) == Some{c} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Number.val(za)}, ha) : {Fl.Rel.maybe(o, _, Fl.Atom.val(env, b)) == Some{c} : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{Fl.Number.val(zb)}, hb) : {Fl.Rel.maybe(o, Some{Fl.Number.val(za)}, _) == Some{c} : Maybe<&2, Bool>}
  Equal.trans(Maybe<&2, Bool>, Fl.Rel.run(o, Fl.Number.val(za), Fl.Number.val(zb)), Nt.Rel.run(o, za, zb), Some{c}, Vn.rel.run(o, za, zb), e)

# the value w of the atom that the test of the numbers at a and b picks
def does.pick(+o: Nt.Rel, +a: Fl.Atom, +b: Fl.Atom, +ay: Fl.Atom, +az: Fl.Atom, +nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +za: Nt.Number, +zb: Nt.Number, +c: Bool, +w: Fl.Val, -v: Cd.Val, ha: Num.at(a, env, za), +hb: Num.at(b, env, zb), e: {Nt.Rel.run(o, za, zb) == Some{c} : Maybe<&2, Bool>},
  g: {Fl.Atom.val(env, Fl.Pick.atom(c, ay, az)) == Some{w} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(R.Cx.env(x), w), v), st: O.Stores(so, v, w), pk: O.Picks(nd, w)) -> O.Does(Fl.Op.pick{o, a, b, ay, az}, nd, so, x, env, v):
  (w, (second.fine(Nt.Rel.is_two(o), env, b, zb, hb),
    ((%Equal.sym(Maybe<&2, Bool>, Fl.Rel.maybe(o, Fl.Atom.val(env, a), Fl.Atom.val(env, b)), Some{c}, rel.is(o, a, b, env, za, zb, c, ha, hb, e)) : {Maybe.bind(&2, Bool, Fl.Val, _, c2 => Fl.Atom.val(env, Fl.Pick.atom(c2, ay, az))) == Some{w} : Maybe<&2, Fl.Val>}; g),
      (d, (st, (pk, O.ever.none(x)))))))
