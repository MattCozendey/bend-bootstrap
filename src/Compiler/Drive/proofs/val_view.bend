# Drive: a value of Flow as a constructor and as a pair
# =====================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_num.bend as N
import ./val_fields.bend as F
import ./val_den.bend as V
import ../../../Shared/proofs/nums.bend as Nu

# Constructors
# ------------

def S.val.view(E, v, x, h):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => S.View.is(Some{Fl.View{k, vs}}, E, z), x, h, ys => i => t => (ys, i, t, {==}))
    case Fl.Val.nat{0n}:
      K.is.use(D.K.nat(0n), z => S.View.is(Fl.Val.view(Fl.Val.nat{0n}), E, z), x, h, (Cd.Val.nil{}, {==}, {==}, {==}))
    case Fl.Val.nat{1n+(+n)}:
      K.is.use(D.K.nat(1n+n), z => S.View.is(Fl.Val.view(Fl.Val.nat{1n+n}), E, z), x, h,
        (D.K.one(D.K.nat(n)), {==}, K.and.i(Ks.Val.is_term(D.K.nat(n)), True{}, V.nat.term(n), {==}), {==}))
    case Fl.Val.u32{U32{+w}}:
      K.is.use(D.K.u32(U32{w}), z => S.View.is(Fl.Val.view(Fl.Val.u32{U32{w}}), E, z), x, h,
        (D.K.one(D.K.word(Nu.n32(), w)), {==}, K.and.i(Ks.Val.is_term(D.K.word(Nu.n32(), w)), True{}, V.word.term(Nu.n32(), w), {==}), {==}))
    case Fl.Val.word{0n, WNil{}}:
      K.is.use(D.K.word(0n, WNil{}), z => S.View.is(Fl.Val.view(Fl.Val.word{0n, WNil{}}), E, z), x, h, (Cd.Val.nil{}, {==}, {==}, {==}))
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      K.is.use(D.K.word(1n+n, WCon{b, w}), z => S.View.is(Fl.Val.view(Fl.Val.word{1n+n, WCon{b, w}}), E, z), x, h,
        (Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(n, w))}, {==}, K.and.i(Ks.Val.is_term(D.K.word(n, w)), True{}, V.word.term(n, w), {==}), {==}))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

# what the view of v says of v
def Back(w: Maybe<&2, Fl.View>, -E: D.Env, -v: Fl.Val) -> Type:
  match w:
    case Some{Fl.View{k, vs}}:
      @+xs: Cd.Val -> @+g: S.Is(E, vs, xs) -> @+t: R.True(Ks.Val.are_terms(xs)) -> S.Is(E, v, D.K.ctor(k, xs))
    case None{}:
      Unit

def view.back(v: Fl.Val, +E: D.Env) -> Back(Fl.Val.view(v), E, v):
  match v:
    case Fl.Val.ctor{+k, +vs}:
      xs => g => t => K.ctor.mk(k, D.Val.den(E, vs), xs, g, t)
    case Fl.Val.nat{0n}:
      xs => g => t => K.is.use(Cd.Val.nil{}, z => S.Is(E, Fl.Val.nat{0n}, D.K.ctor(Nt.Name.zero(), z)), xs, g, {==})
    case Fl.Val.nat{1n+(+n)}:
      xs => g => t => K.is.use(D.K.one(D.K.nat(n)), z => S.Is(E, Fl.Val.nat{1n+n}, D.K.ctor(Nt.Name.succ(), z)), xs, g, {==})
    case Fl.Val.u32{U32{+w}}:
      xs => g => t => K.is.use(D.K.one(D.K.word(Nu.n32(), w)), z => S.Is(E, Fl.Val.u32{U32{w}}, D.K.ctor(Nt.Name.u32(), z)), xs, g, {==})
    case Fl.Val.word{0n, WNil{}}:
      xs => g => t => K.is.use(Cd.Val.nil{}, z => S.Is(E, Fl.Val.word{0n, WNil{}}, D.K.ctor(Pg.Program.name.wnil(), z)), xs, g, {==})
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      xs => g => t => K.is.use(Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(n, w))}, z => S.Is(E, Fl.Val.word{1n+n, WCon{b, w}}, D.K.ctor(Pg.Program.name.wcon(), z)), xs, g, {==})
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def back.move(+E: D.Env, +v: Fl.Val, -w: Maybe<&2, Fl.View>, h: {Fl.Val.view(v) == w : Maybe<&2, Fl.View>}) -> Back(w, E, v):
  %h : Back(_, E, v)
  view.back(v, E)

def S.view.val(E, v, k, vs, xs, h, g, t):
  back.move(E, v, Some{Fl.View{k, vs}}, h)(xs, g, t)

# Pairs
# -----

# the pairs of the fields vs
def chain.den(+vs: Fl.Val, +E: D.Env, +ys: Cd.Val, +h: S.Is(E, vs, ys), +t: R.True(Ks.Val.are_terms(ys))) -> S.Is(E, Fl.Val.chain(vs), D.K.row(ys)):
  match vs:
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => @+t: R.True(Ks.Val.are_terms(z)) -> S.Is(E, Fl.Val.tup{Bk.Quan.Q1{}, a, Fl.Val.chain(b)}, D.K.row(z)), ys, h, +y => +z => i => j => +t2 =>
        K.pair.mk(Bk.Quan.Q1{}, D.Val.den(E, a), D.Val.den(E, Fl.Val.chain(b)), y, D.K.row(z), i, chain.den(b, E, z, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), t2)),
          K.and.i(Ks.Val.is_term(y), Ks.Val.is_term(D.K.row(z)), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), t2), K.row.term(z))))(t)
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => S.Is(E, Fl.Val.chain(Fl.Val.nil{}), D.K.row(z)), ys, h, {==})
    case Fl.Val.odd{_}:
      K.no.use(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), ys, h)
    case Fl.Val.lab{_}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.rfl{}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.opq{}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.tup{_, _, _}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.ctor{_, _}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.nat{_}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.u32{_}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.word{_, _}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.fun{_, _}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})
    case Fl.Val.exp{_, _}:
      V.no.list(S.Is(E, Fl.Val.chain(vs), D.K.row(ys)), vs, E, ys, h, t, {==})

# x is no pair when v is no constructor
def Single(w: Maybe<&2, Fl.View>, -x: Cd.Val) -> Data:
  match w:
    case Some{_}:
      Unit
    case None{}:
      {R.K.is_pair(x) == False{} : Bool}

def two.of(w: Maybe<&2, Fl.View>, +E: D.Env, -x: Cd.Val, h: S.View.is(w, E, x), g: Single(w, x)) -> S.Two.is(Fl.View.two(w), E, x):
  match w:
    case Some{Fl.View{+k, +vs}}:
      (+ys, i, +t, e) = h
      %Equal.sym(Cd.Val, x, D.K.ctor(k, ys), e) : S.Two.is(Some{Fl.Two{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}}, E, _)
      (Cd.Val.lab{k}, D.K.row(ys), {==}, chain.den(vs, E, ys, i, t), {==})
    case None{}:
      g

def is_tup(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.tup{_, _, _}:
      True{}
    case _:
      False{}

def single.of(v: Fl.Val, +E: D.Env, -x: Cd.Val, h: S.Is(E, v, x), n: {is_tup(v) == False{} : Bool}) -> Single(Fl.Val.view(v), x):
  match v:
    case Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => {R.K.is_pair(z) == False{} : Bool}, x, h, {==})
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {R.K.is_pair(z) == False{} : Bool}, x, h, {==})
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {R.K.is_pair(z) == False{} : Bool}, x, h, {==})
    case Fl.Val.tup{+q, +a, +b}:
      K.ft(Single(Fl.Val.view(Fl.Val.tup{q, a, b}), x), n)
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{0n}:
      Unit{}
    case Fl.Val.nat{1n+_}:
      Unit{}
    case Fl.Val.u32{U32{_}}:
      Unit{}
    case Fl.Val.word{0n, WNil{}}:
      Unit{}
    case Fl.Val.word{1n+_, WCon{_, _}}:
      Unit{}
    case Fl.Val.odd{_}:
      K.no.use({R.K.is_pair(x) == False{} : Bool}, x, h)
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => {R.K.is_pair(z) == False{} : Bool}, x, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => {R.K.is_pair(z) == False{} : Bool}, x, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => {R.K.is_pair(z) == False{} : Bool}, x, h, {==})
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {R.K.is_pair(z) == False{} : Bool}, x, h, y => z => i => j => {==})

def two.all(+v: Fl.Val, +E: D.Env, +x: Cd.Val, +h: S.Is(E, v, x)) -> S.Two.is(Fl.Val.two(v), E, x):
  match v:
    case Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => S.Two.is(Some{Fl.Two{q, a, b}}, E, z), x, h, y => z => i => j => t => (y, z, i, j, {==}))
    case Fl.Val.lab{_}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.rfl{}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.opq{}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.ctor{_, _}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.nat{_}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.u32{_}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.word{_, _}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.odd{_}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.fun{_, _}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.exp{_, _}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.nil{}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))
    case Fl.Val.con{_, _}:
      two.of(Fl.Val.view(v), E, x, S.val.view(E, v, x, h), single.of(v, E, x, h, {==}))

def S.val.two(E, v, x, h):
  two.all(v, E, x, h)
