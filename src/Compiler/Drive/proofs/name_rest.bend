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
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# What follows some fields
# ------------------------

# v is a live pair, which ends with w
def Live(-v: Cd.Val, -w: Cd.Val) -> Data:
  Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, y => K1.P2({v == Cd.Val.tup{q, y, w} : Cd.Val}, K1.No(Cd.Quan.is_dead(q)))>>

def live.of(+q: Bk.Quan, +y: Cd.Val, +b: Cd.Val, -w: Cd.Val, d: K1.No(Cd.Quan.is_dead(q)), h: R.Is(Some{b}, w)) -> Live(Cd.Val.tup{q, y, b}, w):
  (q, (y, (Equal.cong(Cd.Val, Cd.Val, a => Cd.Val.tup{q, y, a}, b, w, K1.some.inj(Cd.Val, b, w, h)), d)))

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
  Sigma<&2, &2, Cd.Val, u => K1.P2(R.Is(m, u), R.Is(R.K.live(u), w))>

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
    case +v0 None{}:
      K.no.use(Ends(R.K.rest(v0, m), w), w, h)
# Clean values
# ------------

def Clean(m: Maybe<&2, Cd.Val>) -> Data:
  match m:
    case Some{x}:
      K1.Yes(Ks.Val.is_clean(x))
    case None{}:
      Unit

def live.clean(v: Cd.Val, c: K1.Yes(Ks.Val.is_clean(v))) -> Clean(R.K.live(v)):
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q1{}, +y, +b}:
      K1.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(b), c)
    case Cd.Val.tup{Bk.Quan.Q2{}, +y, +b}:
      K1.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(b), c)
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

def rest.clean(i: Nat, m: Maybe<&2, Cd.Val>, -w: Cd.Val, c: Clean(m), h: R.Is(R.K.rest(i, m), w)) -> K1.Yes(Ks.Val.is_clean(w)):
  match i m:
    case 0n Some{+x}:
      By.maybe(Cd.Val, R.K.live(x), m2 => @c2: Clean(m2) -> @h2: R.Is(m2, w) -> K1.Yes(Ks.Val.is_clean(w)), c2 => h2 => K.no.use(K1.Yes(Ks.Val.is_clean(w)), w, h2), x2 => c2 => h2 => (%K1.some.inj(Cd.Val, x2, w, h2) : K1.Yes(Ks.Val.is_clean(_)); c2))(live.clean(x, c))(h)
    case 1n+p Some{+x}:
      rest.clean(p, R.K.live(x), w, live.clean(x, c), h)
    case _ None{}:
      K.no.use(K1.Yes(Ks.Val.is_clean(w)), w, h)
# a list has no fields
def list.none(i: Nat, -x: Cd.Val, -w: Cd.Val, -G: Type, e: {R.K.live(x) == None{} : Maybe<&2, Cd.Val>}, h: R.Is(R.K.rest(i, Some{x}), w)) -> G:
  match i:
    case 0n:
      K.no.use(G, w, (%e : R.Is(_, w); h))
    case 1n+(+p):
      K.no.use(G, w, (%Tn.rest.none(p) : R.Is(_, w); (%e : R.Is(R.K.rest(p, _), w); h)))

# the name i ends the pair s
def ends.set(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), ht: R.TabOk(t, x, env, r), +i: Nat, +s: Dr.Sym, +so: Dr.Sort, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: K1.Yes(Ks.Val.is_clean(v)), g: R.Sorted(so, None{}, x, i, env, v),
  k: Ends(D.Sym.den(R.Cx.defs(x), r, s), v)) -> R.TabOk(Dr.Tab.set(t, i, Dr.Ent{None{}, Dr.Node.part{s, False{}, None{}}, so, None{}}), x, env, r):
  -t2 = D.Sym.den(D.Env.defs(R.Cx.env(x)), r, s)
  -t1 = R.Known(Dr.Node.part{s, False{}, None{}}, R.Cx.env(x), env, r, v)
  T.tab.set(t, x, env, r, ht, i, Dr.Ent{None{}, Dr.Node.part{s, False{}, None{}}, so, None{}}, v, hi, (c, (Unit{}, ({\{Tuple: +u => \{Tuple: d => l => {\{Tuple: q => \{Tuple: y => \{Tuple: e => live => (q, (y, (v, ((%e : R.Is(t2, _); d), (live, ({==}, Unit{})))))); \{}}; \{}}; \{}} : @l2: Live(u, v) -> t1}(live.use(u, v, l)); \{}}; \{}} : @k2: Ends(t2, v) -> t1}(k), (g, (Unit{}, Unit{}))))))

# the new table, whose names stand for p
def Grows(-t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> Data:
  Sigma<&2, &2, D.Rho(), p => K1.P2(R.Grown(r, p), R.TabOk(t, x, env, p))>

def new.last(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val) -> R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), Dr.Tab.names(t)), v):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Bu.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), _), v)
  Tn.rho.last(r, Some{v})

# the act that goes on with the table t
def names.ok(+t: Dr.Tab, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), g: Grows(t, x, env, r)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, t)}, x, env):
  match g:
    case (+p, (gr, k)):
      (p, (n, T.st.names(s, x, env, r, n, h, t, env, p, gr, k)))

# the name i stands for what follows m fields of the symbol sy
def rest.ok(+sy: Dr.Sym, +m: Nat, +so: Dr.Sort, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v), +c: K1.Yes(Ks.Val.is_clean(v)), +g: R.Sorted(so, None{}, x, i, env, v),
  k: R.Is(R.K.rest(m, D.Sym.den(R.Cx.defs(x), r, sy)), v)) -> R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Tab.rest(Dr.St.tab(s), i, sy, m, so))}, x, env):
  +t3 = O.tab.of(s, x, env, r, n, h)
  +t1 = D.Sym.den(R.Cx.defs(x), r, sy)
  names.ok(Dr.Tab.rest(Dr.St.tab(s), i, sy, m, so), s, x, env, r, n, h, By.nat(m, n2 => @k2: R.Is(R.K.rest(n2, t1), v) -> Grows(Dr.Tab.rest(Dr.St.tab(s), i, sy, n2, so), x, env, r), k2 => (r, (N.grown.refl(r), ends.set(Dr.St.tab(s), x, env, r, t3, i, sy, so, v, hi, c, g, ends.of(t1, v, k2)))), +p => k2 => (+t2: Dr.Ent = Dr.Ent{None{}, Dr.Node.rest{sy, p}, Dr.Sort.any{}, None{}}; {\{Tuple: +u => \{Tuple: +d => l => (+kd = R.Cx.defs(x); +r2 = D.Rho.snoc(r, Some{u}); +gr = N.grown.snoc(r, Some{u}); (r2, (gr, ends.set(Dr.Tab.add(Dr.St.tab(s), t2), x, env, r2, T.tab.add(Dr.St.tab(s), x, env, r, t3, t2, u, (By.maybe(Cd.Val, D.Sym.den(kd, r, sy), m2 => @e: {t1 == m2 : Maybe<&2, Cd.Val>} -> @+h3: R.Is(R.K.rest(p, m2), u) -> K1.Yes(Ks.Val.is_clean(u)), e => +h3 => rest.clean(p, None{}, u, Unit{}, h3), +v2 => e => +h3 => rest.clean(p, Some{v2}, u, N.sym.clean(Dr.St.tab(s), x, env, r, t3, sy, v2, e, {\{Cd.Val.nil: h2 => list.none(p, Cd.Val.nil{}, u, K1.Yes(Ks.Val.is_term(Cd.Val.nil{})), {==}, h2); \{Cd.Val.con: +a => +b => h2 => list.none(p, Cd.Val.con{a, b}, u, K1.Yes(Ks.Val.is_term(Cd.Val.con{a, b})), {==}, h2); \{Cd.Val.lab: _ => h2 => {==}; \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{}}}}}}}}}} : @x2: Cd.Val -> @h2: R.Is(R.K.rest(p, Some{x2}), u) -> K1.Yes(Ks.Val.is_term(x2))}(v2, h3)), h3))({==})(d), (Unit{}, (Tn.rest.less(kd, r, r2, Tn.less.snoc(r, Some{u}), p, sy, u, d), (Unit{}, (Unit{}, Unit{})))))), i, Dr.Tab.next(Dr.St.tab(s)), so, v, T.sym.grow(kd, r, r2, gr, Dr.Sym.nam{i}, v, hi), c, g, (u, (new.last(Dr.St.tab(s), x, env, r, t3, u), l)))))); \{}}; \{}} : @k3: Ends(R.K.rest(p, t1), v) -> Grows(Dr.Tab.set(Dr.Tab.add(Dr.St.tab(s), t2), i, Dr.Ent{None{}, Dr.Node.part{Dr.Tab.next(Dr.St.tab(s)), False{}, None{}}, so, None{}}), x, env, r)}(rest.last(p, t1, v, k2))))(k))

# Rows
# ----

def pair.set(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), ht: R.TabOk(t, x, env, r), +i: Nat, +a: Dr.Sym, +b: Dr.Sym, +y: Cd.Val, +w: Cd.Val, ha: R.is.defs(x, r, a, y), hb: R.is.defs(x, r, b, w), ty: K1.Yes(Ks.Val.is_term(y)), tw: K1.Yes(Ks.Val.is_term(w)),
  hi: R.Is(D.Rho.at(r, i), Te.tup.Q1(y, w)), c: K1.Yes(Ks.Val.is_clean(Te.tup.Q1(y, w)))) -> R.TabOk(Dr.Tab.set(t, i, Dr.Ent{None{}, Dr.Node.tup{Bk.Quan.Q1{}, a, b}, Dr.Sort.any{}, None{}}), x, env, r):
  T.tab.set(t, x, env, r, ht, i, Dr.Ent{None{}, Dr.Node.tup{Bk.Quan.Q1{}, a, b}, Dr.Sort.any{}, None{}}, Te.tup.Q1(y, w), hi,
    (c, (Unit{}, (K.pair.mk(Bk.Quan.Q1{}, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), y, w, ha, hb, K1.and.i(Ks.Val.is_term(y), Ks.Val.is_term(w), ty, tw)), (Unit{}, (Unit{}, Unit{}))))))

# the name i stands for the pairs of a and as
def row.ok(+a: Dr.Sym, +as: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: K1.Yes(Ks.Val.is_clean(v)), k: R.Is(D.Row.den(D.Syms.den(R.Cx.defs(x), r, Con{a, as})), v)) ->
  R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, Dr.St.tab(s), i, a))}, x, env):
  +t2 = O.tab.of(s, x, env, r, n, h)
  +kd = R.Cx.defs(x)
  +t = Dr.St.tab(s)
  -t1 = R.Act.is(Dr.Act.step{Dr.St.names(s, Dr.Row.split(as, t, i, a))}, x, env)
  N.row.use(D.Syms.den(kd, r, Con{a, as}), w => @hi: R.Is(D.Rho.at(r, i), w) -> @c: K1.Yes(Ks.Val.is_clean(w)) -> t1, v, k,
    ys => d => tt => K.con.use(D.Sym.den(kd, r, a), D.Syms.den(kd, r, as), z => @tz: K1.Yes(Ks.Val.are_terms(z)) -> @hi: R.Is(D.Rho.at(r, i), D.K.row(z)) -> @c: K1.Yes(Ks.Val.is_clean(D.K.row(z))) -> t1, ys, d,
      +y => +zs => ha => hs => +tz => hi2 => +c2 => (+t3 = K1.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz); names.ok(Dr.Row.split(as, t, i, a), s, x, env, r, n, h,
        {\{Nil: hs2 => (r, (N.grown.refl(r), pair.set(t, x, env, r, t2, i, a, Dr.Sym.unit(), y, D.K.row(zs), ha, (%K1.some.inj(Cd.Val, Cd.Val.nil{}, zs, hs2) : R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.unit()), D.K.row(_)); {==}), t3, K.row.term(zs), hi2, c2))); \{Con: +b => +rest => hs2 => (+t4: Dr.Ent = Dr.Ent{None{}, Dr.Node.row{Con{b, rest}}, Dr.Sort.any{}, None{}}; (+kd2 = R.Cx.defs(x); +w2 = D.K.row(zs); +r2 = D.Rho.snoc(r, Some{w2}); +gr = N.grown.snoc(r, Some{w2}); (r2, (gr, pair.set(Dr.Tab.add(t, t4), x, env, r2, T.tab.add(t, x, env, r, t2, t4, w2, (K1.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(w2), c2), (Unit{}, (N.row.mk(D.Syms.den(kd2, r2, Con{b, rest}), zs, T.syms.grow(kd2, r, r2, gr, Con{b, rest}, zs, hs2), K1.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), tz)), (Unit{}, (Unit{}, Unit{})))))), i, a, Dr.Tab.next(t), y, w2, T.sym.grow(kd2, r, r2, gr, a, y, ha), new.last(t, x, env, r, t2, w2), t3, K.row.term(zs), T.sym.grow(kd2, r, r2, gr, Dr.Sym.nam{i}, Te.tup.Q1(y, w2), hi2), c2))))); \{}}} : @as2: List<&2, Dr.Sym> -> @hs2: R.is.defs2(x, r, as2, zs) -> Grows(Dr.Row.split(as2, t, i, a), x, env, r)}(as, hs))))(tt))(hi)(c)
