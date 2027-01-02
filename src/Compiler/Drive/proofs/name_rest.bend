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
import ../../../Shared/proofs/split.bend as By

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
      K.no.use(Live(v, w), w, h)
    case Cd.Val.tup{Bk.Quan.Q1{}, +y, +b}:
      live.of(Bk.Quan.Q1{}, y, b, w, {==}, h)
    case Cd.Val.tup{Bk.Quan.Q2{}, +y, +b}:
      live.of(Bk.Quan.Q2{}, y, b, w, {==}, h)
    case Cd.Val.lab{+a0}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.rfl{}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.opq{}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.fun{+a0, +a1, +a2}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.exp{+a0, +a1}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.pap{+a0, +a1, +a2}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.nil{}:
      K.no.use(Live(v, w), w, h)
    case Cd.Val.con{+a0, +a1}:
      K.no.use(Live(v, w), w, h)

# w follows the first component of the value of m
def Ends(-m: Maybe<&2, Cd.Val>, -w: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, u => R.P2(R.Is(m, u), R.Is(R.K.live(u), w))>

def ends.of(m: Maybe<&2, Cd.Val>, -w: Cd.Val, h: R.Is(R.K.rest(0n, m), w)) -> Ends(m, w):
  match m:
    case Some{+u}:
      (u, ({==}, h))
    case None{}:
      K.no.use(Ends(m, w), w, h)

# what follows 1 + p fields ends what follows p fields
def rest.last(p: Nat, m: Maybe<&2, Cd.Val>, -w: Cd.Val, h: R.Is(R.K.rest(1n+p, m), w)) -> Ends(R.K.rest(p, m), w):
  match p m:
    case 0n Some{+x}:
      ends.of(R.K.live(x), w, h)
    case 1n+q Some{+x}:
      rest.last(q, R.K.live(x), w, h)
    case 0n None{}:
      K.no.use(Ends(R.K.rest(0n, m), w), w, h)
    case 1n+q None{}:
      K.no.use(Ends(R.K.rest(1n+q, m), w), w, h)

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

def rest.clean(i: Nat, m: Maybe<&2, Cd.Val>, -w: Cd.Val, c: Clean(m), h: R.Is(R.K.rest(i, m), w)) -> R.True(Ks.Val.is_clean(w)):
  match i m:
    case 0n Some{+x}:
      By.maybe(Cd.Val, R.K.live(x), m2 => @c2: Clean(m2) -> @h2: R.Is(m2, w) -> R.True(Ks.Val.is_clean(w)), c2 => h2 => K.no.use(R.True(Ks.Val.is_clean(w)), w, h2), +x2 => c2 => h2 => (%K.some.inj(Cd.Val, x2, w, h2) : R.True(Ks.Val.is_clean(_)); c2))(live.clean(x, c))(h)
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

# the name i ends the pair s
def ends.set(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), ht: R.TabOk(t, x, env, r), +i: Nat, +s: Dr.Sym, +so: Dr.Sort, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: Ends(D.Sym.den(R.Cx.defs(x), r, s), v)) -> R.TabOk(Dr.Tab.set(t, i, Dr.Ent{None{}, Dr.Node.part{s, False{}, None{}}, so, None{}}), x, env, r):
  T.tab.set(t, x, env, r, ht, i, Dr.Ent{None{}, Dr.Node.part{s, False{}, None{}}, so, None{}}, v, hi, (c, (Unit{}, ({\{Tuple: +u => \{Tuple: d => l => {\{Tuple: +q => \{Tuple: +y => \{Tuple: e => live => (q, (y, (v, ((%e : R.Is(D.Sym.den(D.Env.defs(R.Cx.env(x)), r, s), _); d), (live, ({==}, Unit{})))))); \{}}; \{}}; \{}} : @l2: Live(u, v) -> R.Known(Dr.Node.part{s, False{}, None{}}, R.Cx.env(x), env, r, v)}(live.use(u, v, l)); \{}}; \{}} : @k2: Ends(D.Sym.den(D.Env.defs(R.Cx.env(x)), r, s), v) -> R.Known(Dr.Node.part{s, False{}, None{}}, R.Cx.env(x), env, r, v)}(k), (g, (Unit{}, Unit{}))))))

# the new table, whose names stand for p
def Grows(-t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> Data:
  Sigma<&2, &2, D.Rho(), p => R.P2(R.Grown(r, p), R.TabOk(t, x, env, p))>

def new.last(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val) -> R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), Dr.Tab.names(t)), v):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Bu.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), _), v)
  Tn.rho.last(r, Some{v})

# the act that goes on with the table t
def names.ok(+t: Dr.Tab, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), g: Grows(t, x, env, r)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, t)}, x, env):
  match g:
    case (+p, (gr, k)):
      (p, (n, T.st.names(s, x, env, r, n, h, t, env, p, gr, k)))

# the name i stands for what follows m fields of the symbol sy
def rest.ok(+sy: Dr.Sym, +m: Nat, +so: Dr.Sort, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v), +c: R.True(Ks.Val.is_clean(v)), +g: R.Sorted(so, None{}, x, i, env, v),
  k: R.Is(R.K.rest(m, D.Sym.den(R.Cx.defs(x), r, sy)), v)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Tab.rest(Dr.St.tab(s), i, sy, m, so))}, x, env):
  names.ok(Dr.Tab.rest(Dr.St.tab(s), i, sy, m, so), s, x, env, r, n, h, By.nat(m, n2 => @k2: R.Is(R.K.rest(n2, D.Sym.den(R.Cx.defs(x), r, sy)), v) -> Grows(Dr.Tab.rest(Dr.St.tab(s), i, sy, n2, so), x, env, r), k2 => (r, (N.grown.refl(r), ends.set(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), i, sy, so, v, hi, c, g, ends.of(D.Sym.den(R.Cx.defs(x), r, sy), v, k2)))), +p => k2 => {\{Tuple: +u => \{Tuple: +d => l => (+kd = R.Cx.defs(x); +r2 = D.Rho.snoc(r, Some{u}); +gr = N.grown.snoc(r, Some{u}); (r2, (gr, ends.set(Dr.Tab.add(Dr.St.tab(s), Dr.Ent{None{}, Dr.Node.rest{sy, p}, Dr.Sort.any{}, None{}}), x, env, r2, T.tab.add(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), Dr.Ent{None{}, Dr.Node.rest{sy, p}, Dr.Sort.any{}, None{}}, u, (By.maybe(Cd.Val, D.Sym.den(kd, r, sy), m2 => @e: {D.Sym.den(R.Cx.defs(x), r, sy) == m2 : Maybe<&2, Cd.Val>} -> @+h3: R.Is(R.K.rest(p, m2), u) -> R.True(Ks.Val.is_clean(u)), e => +h3 => rest.clean(p, None{}, u, Unit{}, h3), +v2 => e => +h3 => rest.clean(p, Some{v2}, u, N.sym.clean(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), sy, v2, e, {\{Cd.Val.nil: h2 => list.none(p, Cd.Val.nil{}, u, R.True(Ks.Val.is_term(Cd.Val.nil{})), {==}, h2); \{Cd.Val.con: +a => +b => h2 => list.none(p, Cd.Val.con{a, b}, u, R.True(Ks.Val.is_term(Cd.Val.con{a, b})), {==}, h2); \{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{}}}}}}}}}} : @x2: Cd.Val -> @h2: R.Is(R.K.rest(p, Some{x2}), u) -> R.True(Ks.Val.is_term(x2))}(v2, h3)), h3))({==})(d), (Unit{}, (Tn.rest.less(kd, r, r2, Tn.less.snoc(r, Some{u}), p, sy, u, d), (Unit{}, (Unit{}, Unit{})))))), i, Dr.Tab.next(Dr.St.tab(s)), so, v, T.sym.grow(kd, r, r2, gr, Dr.Sym.nam{i}, v, hi), c, g, (u, (new.last(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), u), l)))))); \{}}; \{}} : @k3: Ends(R.K.rest(p, D.Sym.den(R.Cx.defs(x), r, sy)), v) -> Grows(Dr.Tab.set(Dr.Tab.add(Dr.St.tab(s), Dr.Ent{None{}, Dr.Node.rest{sy, p}, Dr.Sort.any{}, None{}}), i, Dr.Ent{None{}, Dr.Node.part{Dr.Tab.next(Dr.St.tab(s)), False{}, None{}}, so, None{}}), x, env, r)}(rest.last(p, D.Sym.den(R.Cx.defs(x), r, sy), v, k2)))(k))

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

# the name i stands for the pairs of a and as
def row.ok(+a: Dr.Sym, +as: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(Ks.Val.is_clean(v)), k: R.Is(D.Row.den(D.Syms.den(R.Cx.defs(x), r, Con{a, as})), v)) ->
  R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, Dr.St.tab(s), i, a))}, x, env):
  +kd = R.Cx.defs(x)
  +t = Dr.St.tab(s)
  N.row.use(D.Syms.den(kd, r, Con{a, as}), w => @hi: R.Is(D.Rho.at(r, i), w) -> @c: R.True(Ks.Val.is_clean(w)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, t, i, a))}, x, env), v, k,
    +ys => d => +tt => K.con.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, as), z => @tz: R.True(Ks.Val.are_terms(z)) -> @hi: R.Is(D.Rho.at(r, i), D.K.row(z)) -> @c: R.True(Ks.Val.is_clean(D.K.row(z))) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, t, i, a))}, x, env), ys, d,
      +y => +zs => ha => hs => +tz => hi2 => +c2 => names.ok(Dr.Row.split(as, t, i, a), s, x, env, r, n, h,
        {\{Nil: hs2 => (r, (N.grown.refl(r), pair.set(t, x, env, r, O.tab.of(s, x, env, r, n, h), i, a, Dr.Sym.unit(), y, D.K.row(zs), ha, (%K.some.inj(Cd.Val, Cd.Val.nil{}, zs, hs2) : R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.unit()), D.K.row(_)); {==}), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz), row.term(zs), hi2, c2))); \{Con: +b => +rest => hs2 => (+kd2 = R.Cx.defs(x); +w2 = D.K.row(zs); +r2 = D.Rho.snoc(r, Some{w2}); +gr = N.grown.snoc(r, Some{w2}); (r2, (gr, pair.set(Dr.Tab.add(t, Dr.Ent{None{}, Dr.Node.row{Con{b, rest}}, Dr.Sort.any{}, None{}}), x, env, r2, T.tab.add(t, x, env, r, O.tab.of(s, x, env, r, n, h), Dr.Ent{None{}, Dr.Node.row{Con{b, rest}}, Dr.Sort.any{}, None{}}, w2, (K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(w2), c2), (Unit{}, (N.row.mk(D.Syms.den(kd2, r2, Con{b, rest}), zs, T.syms.grow(kd2, r, r2, gr, Con{b, rest}, zs, hs2), K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz)), (Unit{}, (Unit{}, Unit{})))))), i, a, Dr.Tab.next(t), y, w2, T.sym.grow(kd2, r, r2, gr, a, y, ha), new.last(t, x, env, r, O.tab.of(s, x, env, r, n, h), w2), K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz), row.term(zs), T.sym.grow(kd2, r, r2, gr, Dr.Sym.nam{i}, Cd.Val.tup{Bk.Quan.Q1{}, y, w2}, hi2), c2)))); \{}}} : @as2: List<&2, Dr.Sym> -> @hs2: R.Is(D.Syms.den(R.Cx.defs(x), r, as2), zs) -> Grows(Dr.Row.split(as2, t, i, a), x, env, r)}(as, hs)))(tt))(hi)(c)
