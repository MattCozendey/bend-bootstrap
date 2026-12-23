# Drive: a value of Flow in its normal form
# =========================================

import Base
import ../../../Shared/shared.bend as Sd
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
import ./val_view.bend as W

# Rows
# ----

# a list of Flow is as long as the one that it stands for
def length.same(+v: Fl.Val, +E: D.Env, -x: Cd.Val, h: S.Is(E, v, x)) -> {F.Val.length(x) == Fl.Val.length(v) : Nat}:
  match v:
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {F.Val.length(z) == 1n+Fl.Val.length(b) : Nat}, x, h,
        y => +z => i => j => Equal.cong(Nat, Nat, n => 1n+n, F.Val.length(z), Fl.Val.length(b), length.same(b, E, z, j)))
    case Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {F.Val.length(z) == 0n : Nat}, x, h, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => {F.Val.length(z) == 0n : Nat}, x, h, ys => i => t => {==})
    case Fl.Val.nat{0n}:
      K.is.use(D.K.nat(0n), z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.nat{1n+(+n)}:
      K.is.use(D.K.nat(1n+n), z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.u32{U32{+w}}:
      K.is.use(D.K.u32(U32{w}), z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.word{0n, WNil{}}:
      K.is.use(D.K.word(0n, WNil{}), z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      K.is.use(D.K.word(1n+n, WCon{b, w}), z => {F.Val.length(z) == 0n : Nat}, x, h, {==})
    case Fl.Val.odd{_}:
      K.no.use({F.Val.length(x) == 0n : Nat}, x, h)
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => {F.Val.length(z) == 0n : Nat}, x, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => {F.Val.length(z) == 0n : Nat}, x, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => {F.Val.length(z) == 0n : Nat}, x, h, {==})

def S.fields.row(vs, xs, E, h, t):
  %length.same(vs, E, xs, h) : R.Is(Cd.Val.fields(_, D.K.row(xs)), xs)
  F.row.fields(xs, t)

# Fields
# ------

# w are at most n fields, and t in K has the same ones
def Fields.is(w: Maybe<&2, Fl.Val>, -n: Nat, -E: D.Env, -t: Cd.Val) -> Data:
  match w:
    case Some{vs}:
      Sigma<&2, &2, Cd.Val, xs => R.P2(S.Is(E, vs, xs), R.Is(Cd.Val.fields(Fl.Val.length(vs), t), xs))>
    case None{}:
      {R.K.count(n, t) == None{} : Maybe<&2, Nat>}

def count.lab(n: Nat, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(k, Pg.Program.name.unit()) == False{} : Bool}) -> {R.K.count(n, Cd.Val.lab{k}) == None{} : Maybe<&2, Nat>}:
  match n:
    case 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.unit()), False{}, e) : {R.K.count.end(_) == None{} : Maybe<&2, Nat>}
      {==}
    case 1n+_:
      %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.unit()), False{}, e) : {R.K.count.end(_) == None{} : Maybe<&2, Nat>}
      {==}

def end.ok(ok: Bool, +n: Nat, -E: D.Env, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(k, Pg.Program.name.unit()) == ok : Bool}) -> Fields.is(Fl.Fields.end(ok), n, E, Cd.Val.lab{k}):
  match ok:
    case True{}:
      (Cd.Val.nil{}, {==}, (%Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.unit()), True{}, e) : R.Is(Cd.Val.fields.end(_), Cd.Val.nil{}); {==} : R.Is(Cd.Val.fields(0n, Cd.Val.lab{k}), Cd.Val.nil{})))
    case False{}:
      count.lab(n, k, e)

# a live pair before the fields w
def more.ok(w: Maybe<&2, Fl.Val>, -p: Nat, +E: D.Env, +a: Fl.Val, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +d: {Cd.Quan.is_dead(q) == False{} : Bool}, i: S.Is(E, a, y), j: Fields.is(w, p, E, z)) ->
  Fields.is(Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.con{a, vs}, w), 1n+p, E, Cd.Val.tup{q, y, z}):
  match w:
    case Some{+vs}:
      (+xs, g, l) = j
      (Cd.Val.con{y, xs}, K.con.mk(D.Val.den(E, a), D.Val.den(E, vs), y, xs, i, g),
        (%Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, d) : R.Is(Cd.Val.fields.con(_, y, Cd.Val.fields(Fl.Val.length(vs), z)), Cd.Val.con{y, xs});
          (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(Fl.Val.length(vs), z), Some{xs}, l) : R.Is(Cd.Val.fields.con(False{}, y, _), Cd.Val.con{y, xs}); {==}
            : R.Is(Cd.Val.fields.con(False{}, y, Cd.Val.fields(Fl.Val.length(vs), z)), Cd.Val.con{y, xs}))
          : R.Is(Cd.Val.fields(1n+Fl.Val.length(vs), Cd.Val.tup{q, y, z}), Cd.Val.con{y, xs})))
    case None{}:
      %Equal.sym(Maybe<&2, Nat>, R.K.count(p, z), None{}, j) : {R.K.count.con(Cd.Quan.is_dead(q), _) == None{} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, d) : {R.K.count.con(_, None{}) == None{} : Maybe<&2, Nat>}
      {==}

def lt.flip(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == False{} : Bool}) -> R.True(Nat.is_lt(b, a)):
  match a b:
    case 0n 0n:
      K.ft(R.True(Nat.is_lt(0n, 0n)), h)
    case 0n 1n+(+q):
      K.ft(R.True(Nat.is_lt(1n+q, 0n)), h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      lt.flip(p, q, h)

# a constructor of more than n - 1 fields
def count.ctor(n: Nat, +k: List<&2, Word(8n)>, +xs: Cd.Val, h: {Nat.is_lt(F.Val.length(xs), n) == False{} : Bool}) -> {R.K.count(n, D.K.ctor(k, xs)) == None{} : Maybe<&2, Nat>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Nat>, R.K.count(p, D.K.row(xs)), None{}, F.row.many(p, xs, lt.flip(F.Val.length(xs), p, h))) : {R.K.count.con(False{}, _) == None{} : Maybe<&2, Nat>}
      {==}

# a constructor: its label is the first field
def ctor.ok(ok: Bool, +n: Nat, +E: D.Env, +k: List<&2, Word(8n)>, +vs: Fl.Val, +xs: Cd.Val, +i: S.Is(E, vs, xs), +t: R.True(Ks.Val.are_terms(xs)), +e: {Nat.is_lt(Fl.Val.length(vs), n) == ok : Bool}) ->
  Fields.is(Fl.Fields.ctor(ok, Fl.Val.con{Fl.Val.lab{k}, vs}), n, E, D.K.ctor(k, xs)):
  match ok:
    case True{}:
      (Cd.Val.con{Cd.Val.lab{k}, xs}, K.con.mk(Some{Cd.Val.lab{k}}, D.Val.den(E, vs), Cd.Val.lab{k}, xs, {==}, i),
        (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(Fl.Val.length(vs), D.K.row(xs)), Some{xs}, S.fields.row(vs, xs, E, i, t)) : R.Is(Cd.Val.fields.con(False{}, Cd.Val.lab{k}, _), Cd.Val.con{Cd.Val.lab{k}, xs}); {==}
          : R.Is(Cd.Val.fields(1n+Fl.Val.length(vs), D.K.ctor(k, xs)), Cd.Val.con{Cd.Val.lab{k}, xs})))
    case False{}:
      count.ctor(n, k, xs, (%Equal.sym(Nat, F.Val.length(xs), Fl.Val.length(vs), length.same(vs, E, xs, i)) : {Nat.is_lt(_, n) == False{} : Bool}; e))

# the value t, which is no constructor, is no list of fields
def Nothing(w: Maybe<&2, Fl.View>, -n: Nat, -t: Cd.Val) -> Data:
  match w:
    case Some{_}:
      Unit
    case None{}:
      {R.K.count(n, t) == None{} : Maybe<&2, Nat>}

# a value that is a constructor, or none
def view.ok(w: Maybe<&2, Fl.View>, +n: Nat, +E: D.Env, -t: Cd.Val, h: S.View.is(w, E, t), g: Nothing(w, n, t)) -> Fields.is(Fl.Fields.view(w, n), n, E, t):
  match w:
    case Some{Fl.View{+k, +vs}}:
      (+xs, +i, +t2, e) = h
      %Equal.sym(Cd.Val, t, D.K.ctor(k, xs), e) : Fields.is(Fl.Fields.ctor(Nat.is_lt(Fl.Val.length(vs), n), Fl.Val.con{Fl.Val.lab{k}, vs}), n, E, _)
      ctor.ok(Nat.is_lt(Fl.Val.length(vs), n), n, E, k, vs, xs, i, t2, {==})
    case None{}:
      g

# neither a label nor a pair
def Val.is_other(t: Cd.Val) -> Bool:
  match t:
    case Cd.Val.lab{_}:
      False{}
    case Cd.Val.tup{_, _, _}:
      False{}
    case _:
      True{}

def count.other(n: Nat, t: Cd.Val, h: R.True(Val.is_other(t))) -> {R.K.count(n, t) == None{} : Maybe<&2, Nat>}:
  match n t:
    case 0n Cd.Val.lab{+k}:
      K.ff({R.K.count(0n, Cd.Val.lab{k}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.lab{+k}:
      K.ff({R.K.count(1n+p, Cd.Val.lab{k}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.tup{_, _, _}:
      {==}
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      K.ff({R.K.count(1n+p, Cd.Val.tup{q, a, b}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.rfl{}:
      {==}
    case 0n Cd.Val.opq{}:
      {==}
    case 0n Cd.Val.fun{_, _, _}:
      {==}
    case 0n Cd.Val.exp{_, _}:
      {==}
    case 0n Cd.Val.pap{_, _, _}:
      {==}
    case 0n Cd.Val.nil{}:
      {==}
    case 0n Cd.Val.con{_, _}:
      {==}
    case 1n+_ Cd.Val.rfl{}:
      {==}
    case 1n+_ Cd.Val.opq{}:
      {==}
    case 1n+_ Cd.Val.fun{_, _, _}:
      {==}
    case 1n+_ Cd.Val.exp{_, _}:
      {==}
    case 1n+_ Cd.Val.pap{_, _, _}:
      {==}
    case 1n+_ Cd.Val.nil{}:
      {==}
    case 1n+_ Cd.Val.con{_, _}:
      {==}

# neither a label nor a pair, for Flow
def is_plain(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.lab{_}:
      False{}
    case Fl.Val.tup{_, _, _}:
      False{}
    case _:
      True{}

def nothing.of(v: Fl.Val, +n: Nat, +E: D.Env, -t: Cd.Val, h: S.Is(E, v, t), e: R.True(is_plain(v))) -> Nothing(Fl.Val.view(v), n, t):
  match v:
    case Fl.Val.lab{+k}:
      K.ff({R.K.count(n, t) == None{} : Maybe<&2, Nat>}, e)
    case Fl.Val.tup{+q, +a, +b}:
      K.ff({R.K.count(n, t) == None{} : Maybe<&2, Nat>}, e)
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {R.K.count(n, z) == None{} : Maybe<&2, Nat>}, t, h, count.other(n, Cd.Val.rfl{}, {==}))
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {R.K.count(n, z) == None{} : Maybe<&2, Nat>}, t, h, count.other(n, Cd.Val.opq{}, {==}))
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
      K.no.use({R.K.count(n, t) == None{} : Maybe<&2, Nat>}, t, h)
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => {R.K.count(n, z) == None{} : Maybe<&2, Nat>}, t, h, ys => a => d => c => xs => z => count.other(n, Cd.Val.fun{d, c, xs}, {==}),
        ys => a => k => e => xs => z => count.other(n, Cd.Val.pap{k, e, xs}, {==}))
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => {R.K.count(n, z) == None{} : Maybe<&2, Nat>}, t, h, ys => a => c => xs => z => count.other(n, Cd.Val.exp{c, xs}, {==}))
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => {R.K.count(n, z) == None{} : Maybe<&2, Nat>}, t, h, count.other(n, Cd.Val.nil{}, {==}))
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {R.K.count(n, z) == None{} : Maybe<&2, Nat>}, t, h, y => z => i => j => count.other(n, Cd.Val.con{y, z}, {==}))

# the fields that v is in Flow are those that its value is in K
def fields.ok(+n: Nat, +v: Fl.Val, +E: D.Env, +t: Cd.Val, +h: S.Is(E, v, t)) -> Fields.is(Fl.Val.fields(n, v), n, E, t):
  match n v:
    case 0n Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => Fields.is(Fl.Val.fields(0n, Fl.Val.lab{k}), 0n, E, z), t, h, end.ok(Sd.Name.is_eq(k, Pg.Program.name.unit()), 0n, E, k, {==}))
    case 1n+(+p) Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => Fields.is(Fl.Val.fields(1n+p, Fl.Val.lab{k}), 1n+p, E, z), t, h, end.ok(Sd.Name.is_eq(k, Pg.Program.name.unit()), 1n+p, E, k, {==}))
    case 0n Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {R.K.count(0n, z) == None{} : Maybe<&2, Nat>}, t, h, y => z => i => j => t2 => {==})
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q0{}, +a, +b}:
      K.pair.use(Bk.Quan.Q0{}, D.Val.den(E, a), D.Val.den(E, b), z => {R.K.count(1n+p, z) == None{} : Maybe<&2, Nat>}, t, h, y => z => i => j => t2 => {==})
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      K.pair.use(Bk.Quan.Q1{}, D.Val.den(E, a), D.Val.den(E, b), z => Fields.is(Fl.Val.fields(1n+p, Fl.Val.tup{Bk.Quan.Q1{}, a, b}), 1n+p, E, z), t, h,
        y => +z => i => j => t2 => more.ok(Fl.Val.fields(p, b), p, E, a, Bk.Quan.Q1{}, y, z, {==}, i, fields.ok(p, b, E, z, j)))
    case 1n+(+p) Fl.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      K.pair.use(Bk.Quan.Q2{}, D.Val.den(E, a), D.Val.den(E, b), z => Fields.is(Fl.Val.fields(1n+p, Fl.Val.tup{Bk.Quan.Q2{}, a, b}), 1n+p, E, z), t, h,
        y => +z => i => j => t2 => more.ok(Fl.Val.fields(p, b), p, E, a, Bk.Quan.Q2{}, y, z, {==}, i, fields.ok(p, b, E, z, j)))
    case 0n Fl.Val.rfl{}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.opq{}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.ctor{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.nat{_}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.u32{_}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.word{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.odd{_}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.fun{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.exp{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.nil{}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 0n Fl.Val.con{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.rfl{}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.opq{}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.ctor{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.nat{_}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.u32{_}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.word{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.odd{_}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.fun{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.exp{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.nil{}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))
    case 1n+_ Fl.Val.con{_, _}:
      view.ok(Fl.Val.view(v), n, E, t, S.val.view(E, v, t, h), nothing.of(v, n, E, t, h, {==}))

# The normal form
# ---------------

def Val.is_lab(y: Cd.Val) -> Bool:
  match y:
    case Cd.Val.lab{_}:
      True{}
    case _:
      False{}

def is_lab(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.lab{_}:
      True{}
    case _:
      False{}

# only a label stands for a label
def lab.not(v: Fl.Val, +E: D.Env, -y: Cd.Val, h: S.Is(E, v, y), e: {is_lab(v) == False{} : Bool}) -> {Val.is_lab(y) == False{} : Bool}:
  match v:
    case Fl.Val.lab{+k}:
      K.ft({Val.is_lab(y) == False{} : Bool}, e)
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.tup{+q, +a, +b}:
      K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {Val.is_lab(z) == False{} : Bool}, y, h, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => {Val.is_lab(z) == False{} : Bool}, y, h, ys => i => t => {==})
    case Fl.Val.nat{0n}:
      K.is.use(D.K.nat(0n), z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.nat{1n+(+n)}:
      K.is.use(D.K.nat(1n+n), z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.u32{U32{+w}}:
      K.is.use(D.K.u32(U32{w}), z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.word{0n, WNil{}}:
      K.is.use(D.K.word(0n, WNil{}), z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      K.is.use(D.K.word(1n+n, WCon{b, w}), z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.odd{_}:
      K.no.use({Val.is_lab(y) == False{} : Bool}, y, h)
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => {Val.is_lab(z) == False{} : Bool}, y, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => {Val.is_lab(z) == False{} : Bool}, y, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => {Val.is_lab(z) == False{} : Bool}, y, h, {==})
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {Val.is_lab(z) == False{} : Bool}, y, h, y => z => i => j => {==})

def view.dead(y: Cd.Val, -z: Cd.Val) -> {R.K.view(Cd.Val.tup{Bk.Quan.Q0{}, y, z}) == None{} : Maybe<&2, R.Ctor>}:
  match y:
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
      {==}
    case Cd.Val.con{_, _}:
      {==}

def view.none(q: Bk.Quan, y: Cd.Val, +z: Cd.Val, e: {Val.is_lab(y) == False{} : Bool}) -> {R.K.view(Cd.Val.tup{q, y, z}) == None{} : Maybe<&2, R.Ctor>}:
  match q y:
    case Bk.Quan.Q0{} Cd.Val.lab{_}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q0{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.lab{+k}:
      K.ft({R.K.view(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, z}) == None{} : Maybe<&2, R.Ctor>}, e)
    case Bk.Quan.Q2{} Cd.Val.lab{+k}:
      K.ft({R.K.view(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{k}, z}) == None{} : Maybe<&2, R.Ctor>}, e)
    case Bk.Quan.Q1{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q1{} Cd.Val.con{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.rfl{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.opq{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.tup{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.fun{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.exp{_, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.pap{_, _, _}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.nil{}:
      {==}
    case Bk.Quan.Q2{} Cd.Val.con{_, _}:
      {==}

# a pair whose label is k; w: its fields
def norm.of(w: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, -q: Bk.Quan, -E: D.Env, +z: Cd.Val, l: {R.K.view(Cd.Val.tup{q, Cd.Val.lab{k}, z}) == Some{R.Ctor{k, z}} : Maybe<&2, R.Ctor>}, i: Fields.is(w, 15n, E, z)) ->
  R.Norm(Fl.Norm.of(k, w), E, Cd.Val.tup{q, Cd.Val.lab{k}, z}):
  match w:
    case Some{+vs}:
      (xs, g, m) = i
      (k, vs, xs, {==}, g, (z, l, m))
    case None{}:
      (z, l, i)

def ctor.norm(+k: List<&2, Word(8n)>, +vs: Fl.Val, +E: D.Env, +xs: Cd.Val, +i: S.Is(E, vs, xs), t: R.True(Ks.Val.are_terms(xs))) -> R.Norm(Fl.Val.ctor{k, vs}, E, D.K.ctor(k, xs)):
  (k, vs, xs, {==}, i, (D.K.row(xs), {==}, S.fields.row(vs, xs, E, i, t)))

def label.norm(q: Bk.Quan, +k: List<&2, Word(8n)>, +b: Fl.Val, +E: D.Env, -x: Cd.Val, h: S.Is(E, Fl.Val.tup{q, Fl.Val.lab{k}, b}, x)) -> S.Norm.is(Fl.Val.norm(Fl.Val.tup{q, Fl.Val.lab{k}, b}), E, x):
  match q:
    case Bk.Quan.Q0{}:
      K.pair.use(Bk.Quan.Q0{}, Some{Cd.Val.lab{k}}, D.Val.den(E, b), z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, y => z => i => j => t => view.dead(y, z))
    case Bk.Quan.Q1{}:
      K.pair.use(Bk.Quan.Q1{}, Some{Cd.Val.lab{k}}, D.Val.den(E, b), z => R.Norm(Fl.Norm.of(k, Fl.Val.fields(15n, b)), E, z), x, h,
        y => +z => i => j => t => K.is.use(Cd.Val.lab{k}, u => R.Norm(Fl.Norm.of(k, Fl.Val.fields(15n, b)), E, Cd.Val.tup{Bk.Quan.Q1{}, u, z}), y, i, norm.of(Fl.Val.fields(15n, b), k, Bk.Quan.Q1{}, E, z, {==}, fields.ok(15n, b, E, z, j))))
    case Bk.Quan.Q2{}:
      K.pair.use(Bk.Quan.Q2{}, Some{Cd.Val.lab{k}}, D.Val.den(E, b), z => R.Norm(Fl.Norm.of(k, Fl.Val.fields(15n, b)), E, z), x, h,
        y => +z => i => j => t => K.is.use(Cd.Val.lab{k}, u => R.Norm(Fl.Norm.of(k, Fl.Val.fields(15n, b)), E, Cd.Val.tup{Bk.Quan.Q2{}, u, z}), y, i, norm.of(Fl.Val.fields(15n, b), k, Bk.Quan.Q2{}, E, z, {==}, fields.ok(15n, b, E, z, j))))

# a pair whose first component is no label
def pair.norm(+q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +E: D.Env, -x: Cd.Val, h: S.Is(E, Fl.Val.tup{q, a, b}, x), e: {is_lab(a) == False{} : Bool}) -> {R.K.view(x) == None{} : Maybe<&2, R.Ctor>}:
  K.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, y => z => i => j => t => view.none(q, y, z, lab.not(a, E, y, i, e)))

def S.val.norm(E, v, x, h):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.lab{+k}, +b}:
      label.norm(Bk.Quan.Q0{}, k, b, E, x, h)
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{+k}, +b}:
      label.norm(Bk.Quan.Q1{}, k, b, E, x, h)
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.lab{+k}, +b}:
      label.norm(Bk.Quan.Q2{}, k, b, E, x, h)
    case Fl.Val.ctor{+k, +vs}:
      K.ctor.use(k, D.Val.den(E, vs), z => R.Norm(Fl.Val.ctor{k, vs}, E, z), x, h, ys => i => t => ctor.norm(k, vs, E, ys, i, t))
    case Fl.Val.nat{0n}:
      K.is.use(D.K.nat(0n), z => R.Norm(Fl.Val.nat{0n}, E, z), x, h, (Nt.Name.zero(), Fl.Val.nil{}, Cd.Val.nil{}, {==}, {==}, N.nat.zero()))
    case Fl.Val.nat{1n+(+n)}:
      K.is.use(D.K.nat(1n+n), z => R.Norm(Fl.Val.nat{1n+n}, E, z), x, h, (Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{n}, Fl.Val.nil{}}, D.K.one(D.K.nat(n)), {==}, {==},
        (Cd.Val.tup{Bk.Quan.Q1{}, D.K.nat(n), Cd.Val.lab{Pg.Program.name.unit()}}, {==}, {==})))
    case Fl.Val.u32{U32{+w}}:
      K.is.use(D.K.u32(U32{w}), z => R.Norm(Fl.Val.u32{U32{w}}, E, z), x, h, (Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, w}, Fl.Val.nil{}}, D.K.one(D.K.word(32n, w)), {==}, {==},
        (Cd.Val.tup{Bk.Quan.Q1{}, D.K.word(32n, w), Cd.Val.lab{Pg.Program.name.unit()}}, {==}, {==})))
    case Fl.Val.word{0n, WNil{}}:
      K.is.use(D.K.word(0n, WNil{}), z => R.Norm(Fl.Val.word{0n, WNil{}}, E, z), x, h, (Pg.Program.name.wnil(), Fl.Val.nil{}, Cd.Val.nil{}, {==}, {==}, N.word.empty()))
    case Fl.Val.word{1n+(+n), WCon{+b, +w}}:
      K.is.use(D.K.word(1n+n, WCon{b, w}), z => R.Norm(Fl.Val.word{1n+n, WCon{b, w}}, E, z), x, h,
        (Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{n, w}, Fl.Val.nil{}}}, Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(n, w))}, {==}, {==},
          (Cd.Val.tup{Bk.Quan.Q1{}, D.K.bool(b), Cd.Val.tup{Bk.Quan.Q1{}, D.K.word(n, w), Cd.Val.lab{Pg.Program.name.unit()}}}, {==}, {==})))
    case Fl.Val.lab{+k}:
      K.is.use(Cd.Val.lab{k}, z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, {==})
    case Fl.Val.rfl{}:
      K.is.use(Cd.Val.rfl{}, z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, {==})
    case Fl.Val.opq{}:
      K.is.use(Cd.Val.opq{}, z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, {==})
    case Fl.Val.odd{_}:
      K.no.use({R.K.view(x) == None{} : Maybe<&2, R.Ctor>}, x, h)
    case Fl.Val.fun{+f, +vs}:
      V.fun.parts(E, f, vs, z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, ys => a => d => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      V.exp.parts(E, f, vs, z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}:
      K.is.use(Cd.Val.nil{}, z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, {==})
    case Fl.Val.con{+a, +b}:
      K.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {R.K.view(z) == None{} : Maybe<&2, R.Ctor>}, x, h, y => z => i => j => {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.rfl{}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.rfl{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.opq{}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.opq{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.tup{+u, +c, +d}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.tup{u, c, d}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.ctor{+k, +vs}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.ctor{k, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nat{+n}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.nat{n}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{+w}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.u32{w}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.word{+n, +w}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.word{n, w}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.odd{+k}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.odd{k}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.fun{+f, +vs}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.fun{f, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.exp{+f, +vs}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.exp{f, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.nil{}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.nil{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.con{+c, +d}, +b}:
      pair.norm(Bk.Quan.Q1{}, Fl.Val.con{c, d}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.rfl{}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.rfl{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.opq{}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.opq{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.tup{+u, +c, +d}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.tup{u, c, d}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.ctor{+k, +vs}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.ctor{k, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nat{+n}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.nat{n}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.u32{+w}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.u32{w}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.word{+n, +w}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.word{n, w}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.odd{+k}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.odd{k}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.fun{+f, +vs}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.fun{f, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.exp{+f, +vs}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.exp{f, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.nil{}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.nil{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q2{}, Fl.Val.con{+c, +d}, +b}:
      pair.norm(Bk.Quan.Q2{}, Fl.Val.con{c, d}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.rfl{}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.rfl{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.opq{}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.opq{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.tup{+u, +c, +d}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.tup{u, c, d}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.ctor{+k, +vs}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.ctor{k, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nat{+n}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.nat{n}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.u32{+w}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.u32{w}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.word{+n, +w}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.word{n, w}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.odd{+k}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.odd{k}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.fun{+f, +vs}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.fun{f, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.exp{+f, +vs}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.exp{f, vs}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.nil{}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.nil{}, b, E, x, h, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, Fl.Val.con{+c, +d}, +b}:
      pair.norm(Bk.Quan.Q0{}, Fl.Val.con{c, d}, b, E, x, h, {==})
