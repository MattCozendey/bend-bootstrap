# Drive: names that become a pair
# ===============================
#
# What follows some fields of a constructor is built one pair after another: a step of
# St.build says that the name is a component of a pair, whose other name is new.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_build.bend as Bu

# What follows some fields
# ------------------------

# v is a live pair, which ends with w
def Live(-v: Cd.Val, -w: Cd.Val) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, y => R.P2({v == Cd.Val.tup{q, y, w} : Cd.Val}, {Cd.Quan.is_dead(q) == False{} : Bool})>>

def live.of(+q: Bk.Quan, +y: Cd.Val, +b: Cd.Val, -w: Cd.Val, d: {Cd.Quan.is_dead(q) == False{} : Bool}, h: R.Is(Some{b}, w)) -> Live(Cd.Val.tup{q, y, b}, w):
  (q, (y, (Equal.cong(Cd.Val, Cd.Val, a => Cd.Val.tup{q, y, a}, b, w, K.some.inj(Cd.Val, b, w, h)), d)))

def live.use(v: Cd.Val, -w: Cd.Val, h: R.Is(R.K.live(v), w)) -> Live(v, w):
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, +y, +b}:
      K.no.use(Live(Cd.Val.tup{Bk.Quan.Q0{}, y, b}, w), w, h)
    case Cd.Val.tup{Bk.Quan.Q1{}, +y, +b}:
      live.of(Bk.Quan.Q1{}, y, b, w, {==}, h)
    case Cd.Val.tup{Bk.Quan.Q2{}, +y, +b}:
      live.of(Bk.Quan.Q2{}, y, b, w, {==}, h)
    case Cd.Val.lab{+a0}:
      K.no.use(Live(Cd.Val.lab{a0}, w), w, h)
    case Cd.Val.rfl{}:
      K.no.use(Live(Cd.Val.rfl{}, w), w, h)
    case Cd.Val.opq{}:
      K.no.use(Live(Cd.Val.opq{}, w), w, h)
    case Cd.Val.fun{+a0, +a1, +a2}:
      K.no.use(Live(Cd.Val.fun{a0, a1, a2}, w), w, h)
    case Cd.Val.exp{+a0, +a1}:
      K.no.use(Live(Cd.Val.exp{a0, a1}, w), w, h)
    case Cd.Val.pap{+a0, +a1, +a2}:
      K.no.use(Live(Cd.Val.pap{a0, a1, a2}, w), w, h)
    case Cd.Val.nil{}:
      K.no.use(Live(Cd.Val.nil{}, w), w, h)
    case Cd.Val.con{+a0, +a1}:
      K.no.use(Live(Cd.Val.con{a0, a1}, w), w, h)

# w follows the first component of the value of m
def Ends(-m: Maybe<&2, Cd.Val>, -w: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, u => R.P2(R.Is(m, u), R.Is(R.K.live(u), w))>

def ends.of(m: Maybe<&2, Cd.Val>, -w: Cd.Val, h: R.Is(R.K.rest(0n, m), w)) -> Ends(m, w):
  match m:
    case Some{+u}:
      (u, ({==}, h))
    case None{}:
      K.no.use(Ends(None{}, w), w, h)

# what follows 1 + p fields ends what follows p fields
def rest.last(p: Nat, m: Maybe<&2, Cd.Val>, -w: Cd.Val, h: R.Is(R.K.rest(1n+p, m), w)) -> Ends(R.K.rest(p, m), w):
  match p m:
    case 0n Some{+x}:
      ends.of(R.K.live(x), w, h)
    case 1n+q Some{+x}:
      rest.last(q, R.K.live(x), w, h)
    case 0n None{}:
      K.no.use(Ends(R.K.rest(0n, None{}), w), w, h)
    case 1n+q None{}:
      K.no.use(Ends(R.K.rest(1n+q, None{}), w), w, h)

# Clean values
# ------------

def Clean(m: Maybe<&2, Cd.Val>) -> Data:
  match m:
    case Some{x}:
      R.True(Ks.Val.is_clean(x))
    case None{}:
      Unit

def live.clean(v: Cd.Val, c: R.True(Ks.Val.is_clean(v))) -> Clean(R.K.live(v)):
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, +y, +b}:
      K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(b), c)
    case Cd.Val.tup{Bk.Quan.Q2{}, +y, +b}:
      K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(b), c)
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

def clean.at(m: Maybe<&2, Cd.Val>, -w: Cd.Val, c: Clean(m), h: R.Is(m, w)) -> R.True(Ks.Val.is_clean(w)):
  match m:
    case Some{+x}:
      %K.some.inj(Cd.Val, x, w, h) : R.True(Ks.Val.is_clean(_))
      c
    case None{}:
      K.no.use(R.True(Ks.Val.is_clean(w)), w, h)

def rest.clean(i: Nat, m: Maybe<&2, Cd.Val>, -w: Cd.Val, c: Clean(m), h: R.Is(R.K.rest(i, m), w)) -> R.True(Ks.Val.is_clean(w)):
  match i m:
    case 0n Some{+x}:
      clean.at(R.K.live(x), w, live.clean(x, c), h)
    case 1n+p Some{+x}:
      rest.clean(p, R.K.live(x), w, live.clean(x, c), h)
    case 0n None{}:
      K.no.use(R.True(Ks.Val.is_clean(w)), w, h)
    case 1n+p None{}:
      K.no.use(R.True(Ks.Val.is_clean(w)), w, h)

# a list has no fields
def list.none(i: Nat, -x: Cd.Val, -w: Cd.Val, -G: Type, e: {R.K.live(x) == None{} : Maybe<&2, Cd.Val>}, h: R.Is(R.K.rest(i, Some{x}), w)) -> G:
  match i:
    case 0n:
      K.no.use(G, w, (%e : R.Is(_, w); h))
    case 1n+(+p):
      K.no.use(G, w, (%Tn.rest.none(p) : R.Is(_, w); (%e : R.Is(R.K.rest(p, _), w); h)))

def rest.term(+i: Nat, x: Cd.Val, -w: Cd.Val, h: R.Is(R.K.rest(i, Some{x}), w)) -> R.True(Ks.Val.is_term(x)):
  match x:
    case Cd.Val.nil{}:
      list.none(i, Cd.Val.nil{}, w, R.True(Ks.Val.is_term(Cd.Val.nil{})), {==}, h)
    case Cd.Val.con{+a, +b}:
      list.none(i, Cd.Val.con{a, b}, w, R.True(Ks.Val.is_term(Cd.Val.con{a, b})), {==}, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}

# what follows i fields of a symbol is clean
def sym.rest(m: Maybe<&2, Cd.Val>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), ht: R.TabOk(t, x, env, r), +s: Dr.Sym, +i: Nat, -w: Cd.Val, e: {D.Sym.den(R.Cx.defs(x), r, s) == m : Maybe<&2, Cd.Val>}, +h: R.Is(R.K.rest(i, m), w)) -> R.True(Ks.Val.is_clean(w)):
  match m:
    case Some{+v}:
      rest.clean(i, Some{v}, w, N.sym.clean(t, x, env, r, ht, s, v, e, rest.term(i, v, w, h)), h)
    case None{}:
      rest.clean(i, None{}, w, Unit{}, h)

# A name that ends a pair
# -----------------------

def ends.pair(+s: Dr.Sym, +E: D.Env, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, -u: Cd.Val, d: R.Is(D.Sym.den(D.Env.defs(E), r, s), u), l: Live(u, v)) -> R.Known(Dr.Node.part{s, False{}, None{}}, E, env, r, v):
  match l:
    case (+q, (+y, (e, live))):
      (q, (y, (v, ((%e : R.Is(D.Sym.den(D.Env.defs(E), r, s), _); d), (live, ({==}, Unit{}))))))

def ends.known(+s: Dr.Sym, +E: D.Env, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, k: Ends(D.Sym.den(D.Env.defs(E), r, s), v)) -> R.Known(Dr.Node.part{s, False{}, None{}}, E, env, r, v):
  match k:
    case (+u, (d, l)):
      ends.pair(s, E, env, r, v, u, d, live.use(u, v, l))

# the name i ends the pair s
def ends.set(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), ht: R.TabOk(t, x, env, r), +i: Nat, +s: Dr.Sym, +so: Dr.Sort, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: Ends(D.Sym.den(R.Cx.defs(x), r, s), v)) -> R.TabOk(Dr.Tab.set(t, i, Dr.Ent{None{}, Dr.Node.part{s, False{}, None{}}, so, None{}}), x, env, r):
  T.tab.set(t, x, env, r, ht, i, Dr.Ent{None{}, Dr.Node.part{s, False{}, None{}}, so, None{}}, v, hi, (c, (Unit{}, (ends.known(s, R.Cx.env(x), env, r, v, k), (g, (Unit{}, Unit{}))))))

# the new table, whose names stand for p
def Grows(-t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> Data:
  Sigma<&2, &2, D.Rho(), p => R.P2(R.Grown(r, p), R.TabOk(t, x, env, p))>

def new.last(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val) -> R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), Dr.Tab.names(t)), v):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Bu.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), _), v)
  Tn.rho.last(r, Some{v})

# one name more, for the pair u that the name i ends
def rest.more(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +i: Nat, +s: Dr.Sym, +p: Nat, +so: Dr.Sort, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: Ends(R.K.rest(p, D.Sym.den(R.Cx.defs(x), r, s)), v)) -> Grows(Dr.Tab.set(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.rest{s, p}, Dr.Sort.any{}, None{}}), i, Dr.Ent{None{}, Dr.Node.part{Dr.Tab.next(t), False{}, None{}}, so, None{}}), x, env, r):
  match k:
    case (+u, (+d, l)):
      +kd = R.Cx.defs(x)
      +r2 = D.Rho.snoc(r, Some{u})
      +gr = N.grown.snoc(r, Some{u})
      (r2, (gr, ends.set(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.rest{s, p}, Dr.Sort.any{}, None{}}), x, env, r2,
        T.tab.add(t, x, env, r, ht, Dr.Ent{None{}, Dr.Node.rest{s, p}, Dr.Sort.any{}, None{}}, u, (sym.rest(D.Sym.den(kd, r, s), t, x, env, r, ht, s, p, u, {==}, d), (Unit{}, (Tn.rest.less(kd, r, r2, Tn.less.snoc(r, Some{u}), p, s, u, d), (Unit{}, (Unit{}, Unit{})))))),
        i, Dr.Tab.next(t), so, v, T.sym.grow(kd, r, r2, gr, Dr.Sym.nam{i}, v, hi), c, g, (u, (new.last(t, x, env, r, ht, u), l)))))

def rest.tab(n: Nat, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +i: Nat, +s: Dr.Sym, +so: Dr.Sort, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: R.Is(R.K.rest(n, D.Sym.den(R.Cx.defs(x), r, s)), v)) -> Grows(Dr.Tab.rest(t, i, s, n, so), x, env, r):
  match n:
    case 0n:
      (r, (N.grown.refl(r), ends.set(t, x, env, r, ht, i, s, so, v, hi, c, g, ends.of(D.Sym.den(R.Cx.defs(x), r, s), v, k))))
    case 1n+(+p):
      rest.more(t, x, env, r, ht, i, s, p, so, v, hi, c, g, rest.last(p, D.Sym.den(R.Cx.defs(x), r, s), v, k))

# the act that goes on with the table t
def names.ok(+t: Dr.Tab, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), g: Grows(t, x, env, r)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, t)}, x, env):
  match g:
    case (+p, (gr, k)):
      (p, (n, T.st.names(s, x, env, r, n, h, t, env, p, gr, k)))

# the name i stands for what follows m fields of the symbol sy
def rest.ok(+sy: Dr.Sym, +m: Nat, +so: Dr.Sort, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: R.Is(R.K.rest(m, D.Sym.den(R.Cx.defs(x), r, sy)), v)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Tab.rest(Dr.St.tab(s), i, sy, m, so))}, x, env):
  names.ok(Dr.Tab.rest(Dr.St.tab(s), i, sy, m, so), s, x, env, r, n, h, rest.tab(m, Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), i, sy, so, v, hi, c, g, k))

# Rows
# ----

def row.term(zs: Cd.Val) -> R.True(Ks.Val.is_term(D.K.row(zs))):
  match zs:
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

def pair.set(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), ht: R.TabOk(t, x, env, r), +i: Nat, +a: Dr.Sym, +b: Dr.Sym, +y: Cd.Val, +w: Cd.Val, ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), y), hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), w), ty: R.True(Ks.Val.is_term(y)), tw: R.True(Ks.Val.is_term(w)),
  hi: R.Is(D.Rho.at(r, i), Cd.Val.tup{Bk.Quan.Q1{}, y, w}), c: R.True(Ks.Val.is_clean(Cd.Val.tup{Bk.Quan.Q1{}, y, w}))) -> R.TabOk(Dr.Tab.set(t, i, Dr.Ent{None{}, Dr.Node.tup{Bk.Quan.Q1{}, a, b}, Dr.Sort.any{}, None{}}), x, env, r):
  T.tab.set(t, x, env, r, ht, i, Dr.Ent{None{}, Dr.Node.tup{Bk.Quan.Q1{}, a, b}, Dr.Sort.any{}, None{}}, Cd.Val.tup{Bk.Quan.Q1{}, y, w}, hi,
    (c, (Unit{}, (K.pair.mk(Bk.Quan.Q1{}, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), y, w, ha, hb, K.and.i(Ks.Val.is_term(y), Ks.Val.is_term(w), ty, tw)), (Unit{}, (Unit{}, Unit{}))))))

# the fields of the row are a and as
def row.con(as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +i: Nat, +a: Dr.Sym, +y: Cd.Val, +zs: Cd.Val, ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), y), hs: R.Is(D.Syms.den(R.Cx.defs(x), r, as), zs), ty: R.True(Ks.Val.is_term(y)),
  tz: R.True(Ks.Val.are_terms(zs)), hi: R.Is(D.Rho.at(r, i), Cd.Val.tup{Bk.Quan.Q1{}, y, D.K.row(zs)}), +c: R.True(Ks.Val.is_clean(Cd.Val.tup{Bk.Quan.Q1{}, y, D.K.row(zs)}))) -> Grows(Dr.Row.split(as, t, i, a), x, env, r):
  match as:
    case Nil{}:
      (r, (N.grown.refl(r), pair.set(t, x, env, r, ht, i, a, Dr.Sym.unit(), y, D.K.row(zs), ha, (%K.some.inj(Cd.Val, Cd.Val.nil{}, zs, hs) : R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.unit()), D.K.row(_)); {==}), ty, row.term(zs), hi, c)))
    case Con{+b, +rest}:
      +kd = R.Cx.defs(x)
      +w = D.K.row(zs)
      +r2 = D.Rho.snoc(r, Some{w})
      +gr = N.grown.snoc(r, Some{w})
      (r2, (gr, pair.set(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.row{Con{b, rest}}, Dr.Sort.any{}, None{}}), x, env, r2,
        T.tab.add(t, x, env, r, ht, Dr.Ent{None{}, Dr.Node.row{Con{b, rest}}, Dr.Sort.any{}, None{}}, w,
          (K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(w), c), (Unit{}, (N.row.mk(D.Syms.den(kd, r2, Con{b, rest}), zs, T.syms.grow(kd, r, r2, gr, Con{b, rest}, zs, hs), tz), (Unit{}, (Unit{}, Unit{})))))),
        i, a, Dr.Tab.next(t), y, w, T.sym.grow(kd, r, r2, gr, a, y, ha), new.last(t, x, env, r, ht, w), ty, row.term(zs), T.sym.grow(kd, r, r2, gr, Dr.Sym.nam{i}, Cd.Val.tup{Bk.Quan.Q1{}, y, w}, hi), c)))

# the name i stands for the pairs of a and as
def row.ok(+a: Dr.Sym, +as: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), k: R.Is(D.Row.den(D.Syms.den(R.Cx.defs(x), r, Con{a, as})), v)) ->
  R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, Dr.St.tab(s), i, a))}, x, env):
  +kd = R.Cx.defs(x)
  +t = Dr.St.tab(s)
  N.row.use(D.Syms.den(kd, r, Con{a, as}), w => @hi: R.Is(D.Rho.at(r, i), w) -> @c: R.True(Ks.Val.is_clean(w)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, t, i, a))}, x, env), v, k,
    +ys => d => +tt => K.con.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, as), z => @tz: R.True(Ks.Val.are_terms(z)) -> @hi: R.Is(D.Rho.at(r, i), D.K.row(z)) -> @c: R.True(Ks.Val.is_clean(D.K.row(z))) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, t, i, a))}, x, env), ys, d,
      +y => +zs => ha => hs => +tz => hi2 => c2 => names.ok(Dr.Row.split(as, t, i, a), s, x, env, r, n, h,
        row.con(as, t, x, env, r, O.tab.of(s, x, env, r, n, h), i, a, y, zs, ha, hs, K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz), K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz), hi2, c2)))(tt))(hi)(c)
