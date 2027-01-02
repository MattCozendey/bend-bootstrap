# Drive: names that an operation builds
# =====================================
#
# One lemma for each node that St.build builds with an operation of Flow.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as Vn
import ./val_pack.bend as P
import ./name_sort.bend as S
import ./name_pair.bend as N
import ./name_parts.bend as Pt
import ./name_op.bend as O
import ./name_ops.bend as Os
import ./name_num.bend as Nu
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./code_sym.bend as Scode_s
import ./run_kit.bend as Run
import ./terms.bend as Te

# Tests before an operation
# -------------------------

def if.ok(ok: Bool, -act: Unit -> Dr.Act, -x: R.Cx, +env: Fl.Val, f: @e: K1.Yes(ok) -> R.Act.is(act(Unit{}), x, env)) -> R.Act.is(Dr.St.build.if(ok, act), x, env):
  match ok:
    case True{}:
      f({==})
    case False{}:
      Unit{}

def names.of(t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), h: R.TabOk(t, x, env, r)) -> {Dr.Tab.names(t) == D.Rho.length(r) : Nat}:
  match t:
    case Dr.Tab{_, _, _}:
      match h:
        case (_, (e, _)):
          e

# a name that stands for a value is one of the table
def name.lt(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +i: Nat, -v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v)) -> K1.Yes(Nat.is_lt(i, Dr.Tab.names(t))):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), names.of(t, x, env, r, h)) : K1.Yes(Nat.is_lt(i, _))
  Tn.length.at(r, i, v, hi)

# Pairs
# -----

def tup.ok(+q: Bk.Quan, +a: Dr.Sym, +b: Dr.Sym, +so: Dr.Sort, st: @v: Cd.Val -> @w: Fl.Val -> O.Stores(so, v, w), +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.tup{q, a, b}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.tup{q, a, b}, so, up}, x, i, env, r, v), k: R.Is(D.Pair.den(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b)), v)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.tup{q, a, b}, as => Dr.Tup.op(q, as)), x, env):
  +kd = R.Cx.defs(x)
  +t = Dr.St.tab(s)
  K.pair.use(q, D.Sym.den(kd, r, a), D.Sym.den(kd, r, b), w => @g: {w == v : Cd.Val} -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b]), s, i, Dr.Node.tup{q, a, b}, as => Dr.Tup.op(q, as)), x, env), v, k, +y => +z => ha => hb => +tt => g =>
    O.got.ok(Dr.Tab.atoms(t, [a, b]), s, x, env, r, n, h, i, Dr.Node.tup{q, a, b}, so, up, v, hi, e, he, as => Dr.Tup.op(q, as), [a, b], Te.con.con(y, z), {==},
      T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), [a, b], Te.con.con(y, z), Scode_s.con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, [b]), y, Cd.Val.con{z, Cd.Val.nil{}}, ha, Scode_s.con.mk(D.Sym.den(kd, r, b), Some{Cd.Val.nil{}}, z, Cd.Val.nil{}, hb, {==}))),
      as => e2 => sp => t2 => (%g : O.Does(Dr.Tup.op(q, as), Dr.Node.tup{q, a, b}, so, x, env, _);
        Os.does.tup(q, a, b, so, x, env, as, y, z, sp, K1.and.l(Ks.Val.is_term(y), Ks.Val.is_term(z), tt), K1.and.r(Ks.Val.is_term(y), Ks.Val.is_term(z), tt), st(Cd.Val.tup{q, y, z})))))({==})

# the constructor k of the fields ss. st: how it is stored, for the atoms as of the fields
def ctor.ok(+k: List<&2, Word(8n)>, +ss: List<&2, Dr.Sym>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.ctor{k, ss}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.ctor{k, ss}, so, up}, x, i, env, r, v), c: R.Is(D.Ctor.den(k, D.Syms.den(R.Cx.defs(x), r, ss)), v),
  st: @+ys: Cd.Val -> @+d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), ys) -> @+as: List<&2, Fl.Atom> -> @+ea: {Dr.Tab.atoms(Dr.St.tab(s), ss) == Dr.Got.ok{as} : Dr.Got} -> @+vs: Fl.Val -> @+ev: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>} -> O.Stores(so, D.K.ctor(k, ys), Fl.Val.pack(k, vs))) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs}), x, env):
  +t = Dr.St.tab(s)
  K.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, ss), w => @g: {w == v : Cd.Val} -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.ctor{k, ss}, bs => Fl.Op.ctor{k, bs}), x, env), v, c, +ys => +d => +tt => g =>
    O.got.ok(Dr.Tab.atoms(t, ss), s, x, env, r, n, h, i, Dr.Node.ctor{k, ss}, so, up, v, hi, e, he, bs => Fl.Op.ctor{k, bs}, ss, ys, {==}, T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), ss, ys, d),
      as => e2 => sp => t2 => (%g : O.Does(Fl.Op.ctor{k, as}, Dr.Node.ctor{k, ss}, so, x, env, _); {\{Tuple: +vs2 => \{Tuple: +e3 => d2 => Os.does.ctor(k, Dr.Node.ctor{k, ss}, so, x, env, as, ys, vs2, e3, d2, tt, st(ys, d, as, e2)(vs2, e3), Unit{}); \{}}; \{}} : @sp2: O.Spread(as, R.Cx.env(x), env, ys) -> O.Does(Fl.Op.ctor{k, as}, Dr.Node.ctor{k, ss}, so, x, env, D.K.ctor(k, ys))}(sp))))({==})

# Succ of a Nat
# -------------

def unone(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, _, Cd.Val.tup{_, y, _}}:
      y
    case _:
      d

def is_one(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{_, _, Cd.Val.tup{_, _, _}}:
      True{}
    case _:
      False{}

# Operations on two numbers
# -------------------------

def nums.two(+a: Dr.Sym, +b: Dr.Sym, +rest: List<&2, Dr.Sym>, +t: Dr.Tab, +h: K1.Yes(Dr.Syms.are_nums(Con{a, Con{b, rest}}, t))) -> K1.P3(K1.Yes(Te.is_num.look(t, a)), K1.Yes(Te.is_num.look(t, b)), K1.Yes(Dr.Syms.are_nums(rest, t))):
  +p = Te.is_num.look(t, a)
  +q = Te.is_num.look(t, b)
  +z = Dr.Syms.are_nums(rest, t)
  (K1.and.l(p, Bool.and(q, z), h), (K1.and.l(q, z, K1.and.r(p, Bool.and(q, z), h)), K1.and.r(q, z, K1.and.r(p, Bool.and(q, z), h))))

# the values of the symbols of a prim
def Prim.list(+p: Nt.Prim, +a: Dr.Sym, +b: Dr.Sym, +x: R.Cx, +r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, y => R.Is(D.Syms.den(R.Cx.defs(x), r, [a, b]), y)>

# Picks
# -----

def imm.val(+p: Fl.Val, -u: Fl.Atom, -env: Fl.Val, -v: Fl.Val, l: {Dr.Look.atom(Dr.Look.imm{p}) == Dr.Got.ok{[u]} : Dr.Got}, e: {Fl.Atom.val(env, u) == Some{v} : Maybe<&2, Fl.Val>}) -> {v == p : Fl.Val}:
  Equal.sym(Fl.Val, p, v, K1.some.inj(Fl.Val, p, v, (%Equal.sym(Fl.Atom, Fl.Atom.imm{p}, u, Nu.imm.atom(p, u, l)) : {Fl.Atom.val(env, _) == Some{v} : Maybe<&2, Fl.Val>}; e)))

def picks.of(c: Bool, +o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, s: Dr.Sym, t: Dr.Sym, +u: Fl.Atom, +w: Fl.Atom, -env: Fl.Val, +v: Fl.Val, -tb: Dr.Tab, ls: {Dr.Look.atom(Dr.Tab.look(tb, s)) == Dr.Got.ok{[u]} : Dr.Got}, lt: {Dr.Look.atom(Dr.Tab.look(tb, t)) == Dr.Got.ok{[w]} : Dr.Got},
  e: {Fl.Atom.val(env, Fl.Pick.atom(c, u, w)) == Some{v} : Maybe<&2, Fl.Val>}) -> O.Picks(Dr.Node.pick{o, a, b, s, t}, v):
  match c s t:
    case True{} Dr.Sym.imm{+p} Dr.Sym.imm{_}:
      (c, imm.val(p, u, env, v, ls, e))
    case False{} Dr.Sym.imm{_} Dr.Sym.imm{+q}:
      (c, imm.val(q, w, env, v, lt, e))
    case _ Dr.Sym.nam{_} _:
      Unit{}
    case _ Dr.Sym.con{_, _} _:
      Unit{}
    case _ Dr.Sym.imm{_} Dr.Sym.nam{_}:
      Unit{}
    case _ Dr.Sym.imm{_} Dr.Sym.con{_, _}:
      Unit{}

# the value v is at the atom a, stored as the sort so says
def Chosen(-so: Dr.Sort, -a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, y => K1.P3({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, R.is.den(x, y, v), O.Stores(so, v, y))>

def chosen.num(+t0: Nt.Num, +a: Fl.Atom, -x: R.Cx, +env: Fl.Val, -v: Cd.Val, h: Sigma<&2, &2, Fl.Val, y => K1.P2({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, R.is.den(x, y, v))>, g: Nu.Stored(a, env, v)) -> Chosen(Dr.Sort.num{t0}, a, x, env, v):
  match h:
    case (+y, (+e, d)):
      match g:
        case (+z, (e2, s)):
          (y, (e, (d, (z, (e2, K1.some.inj(Fl.Val, y, Fl.Number.val(z), (%e : {_ == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}; s)))))))

# the symbol s with the value v is at its atom u
def sym.chosen(+s: Dr.Sym, +so: Dr.Sort, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +ht: R.TabOk(t, x, env, r), +v: Cd.Val, +u: Fl.Atom, +lu: {Dr.Look.atom(Dr.Tab.look(t, s)) == Dr.Got.ok{[u]} : Dr.Got}, +d: R.is.defs(x, r, s, v),
  n: @e: K1.Yes(Nu.is_num(so)) -> K1.Yes(Te.is_num.look(t, s))) -> Chosen(so, u, x, env, v):
  {\{Dr.Sort.num: t0 => h2 => g2 => chosen.num(t0, u, x, env, v, h2, g2({==})); \{Dr.Sort.any: \{Tuple: y => \{Tuple: e2 => d2 => g2 => (y, (e2, (d2, Unit{}))); \{}}; \{}}; \{Dr.Sort.free: \{Tuple: y => \{Tuple: e2 => d2 => g2 => (y, (e2, (d2, Unit{}))); \{}}; \{}}; \{Dr.Sort.data: \{Tuple: y => \{Tuple: e2 => d2 => g2 => (y, (e2, (d2, Unit{}))); \{}}; \{}}; \{}}}}} : @so2: Dr.Sort -> @h2: Sigma<&2, &2, Fl.Val, y2 => K1.P2({Fl.Atom.val(env, u) == Some{y2} : Maybe<&2, Fl.Val>}, R.is.den(x, y2, v))> -> @g2: (@e3: K1.Yes(Nu.is_num(so2)) -> Nu.Stored(u, env, v)) -> Chosen(so2, u, x, env, v)}(so, Tn.vals.at(Fl.Atom.val(env, u), R.Cx.env(x), v, Nu.look.den(Dr.Tab.look(t, s), s, x, env, r, v, Tn.look(s, t, x, env, r, ht, v, d), u, lu)), e => Nu.sym.stored(s, t, x, env, r, ht, v, d, n(e), u, lu))

# the values of the symbols of a pick
def Syms.are(-ss: List<&2, Dr.Sym>, -x: R.Cx, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.is.defs2(x, r, ss, ys)>

def syms.two(+a: Dr.Sym, +b: Dr.Sym, +rest: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +y: Cd.Val, +z: Cd.Val, ha: R.is.defs(x, r, a, y), hb: R.is.defs(x, r, b, z), h: Syms.are(rest, x, r)) -> Syms.are(Con{a, Con{b, rest}}, x, r):
  match h:
    case (+ys, d):
      +kd = R.Cx.defs(x)
      (Cd.Val.con{y, Cd.Val.con{z, ys}}, Scode_s.con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, Con{b, rest}), y, Cd.Val.con{z, ys}, ha, Scode_s.con.mk(D.Sym.den(kd, r, b), D.Syms.den(kd, r, rest), z, ys, hb, d)))

def pick.list(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v)) -> Syms.are([a, b, s1, s2], x, r):
  match k:
    case (+za, (+zb, (+c, (da, (db, (_, (dv, (_, dw)))))))):
      syms.two(a, b, [s1, s2], x, r, D.K.num(za), D.K.num(zb), da, db, {\{True: d2 => \{Tuple: w => e => syms.two(s1, s2, Nil{}, x, r, v, w, d2, e, (Cd.Val.nil{}, {==})); \{}}; \{False: d2 => \{Tuple: w => e => syms.two(s1, s2, Nil{}, x, r, w, v, e, d2, (Cd.Val.nil{}, {==})); \{}}; \{}}} : @c2: Bool -> @d2: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c2, s1, s2)), v) -> @h2: Sigma<&2, &2, Cd.Val, w2 => R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(Bool.not(c2), s1, s2)), w2)> -> Syms.are([s1, s2], x, r)}(c, dv, dw))

def pick.of(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up}, x, i, env, r, v), +k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v),
  +na: K1.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), a))), +nb: K1.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), b))), q: @e: K1.Yes(Nu.is_num(so)) -> K1.P2(K1.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), s1))), K1.Yes(Dr.Look.is_num(Dr.Tab.look(Dr.St.tab(s), s2)))), d: Syms.are([a, b, s1, s2], x, r)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env):
  match d:
    case (+ys, d1):
      +t = Dr.St.tab(s)
      +ht = {O.tab.of(s, x, env, r, n, h) : R.TabOk(t, x, env, r)}
      O.got.ok(Dr.Tab.atoms(t, [a, b, s1, s2]), s, x, env, r, n, h, i, Dr.Node.pick{o, a, b, s1, s2}, so, up, v, hi, e, he, bs => Dr.Pick.op(o, bs), [a, b, s1, s2], ys, {==}, T.atoms.ok(t, x, env, r, ht, [a, b, s1, s2], ys, d1),
        +as => +e2 => sp => t2 => {\{Tuple: +p1 => \{Tuple: +p2 => \{Tuple: +u => \{Tuple: +w => \{Tuple: e4 => \{Tuple: lp => \{Tuple: lq => \{Tuple: lu0 => lw0 => \{Tuple: +za => \{Tuple: +zb => \{Tuple: +c => \{Tuple: da => \{Tuple: db => \{Tuple: rel => \{Tuple: dv => _ => (+lu = {lu0 : {Dr.Look.atom(Dr.Tab.look(t, s1)) == Dr.Got.ok{[u]} : Dr.Got}}; +lw = {lw0 : {Dr.Look.atom(Dr.Tab.look(t, s2)) == Dr.Got.ok{[w]} : Dr.Got}}; %Equal.sym(List<&2, Fl.Atom>, as, [p1, p2, u, w], e4) : O.Does(Dr.Pick.op(o, _), Dr.Node.pick{o, a, b, s1, s2}, so, x, env, v); {\{Tuple: +y => \{Tuple: +e22 => \{Tuple: d3 => st => Os.does.pick(o, p1, p2, u, w, Dr.Node.pick{o, a, b, s1, s2}, so, x, env, za, zb, c, y, v, Nu.num.same(za, p1, env, D.K.num(za), {==}, Nu.sym.stored(a, t, x, env, r, ht, D.K.num(za), da, na, p1, lp)), Nu.num.same(zb, p2, env, D.K.num(zb), {==}, Nu.sym.stored(b, t, x, env, r, ht, D.K.num(zb), db, nb, p2, lq)), rel, e22, d3, st, picks.of(c, o, a, b, s1, s2, u, w, env, y, t, lu, lw, e22)); \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Fl.Val, y2 => K1.P3({Fl.Atom.val(env, Fl.Pick.atom(c, u, w)) == Some{y2} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), y2), v), O.Stores(so, v, y2))> -> O.Does(Dr.Pick.op(o, [p1, p2, u, w]), Dr.Node.pick{o, a, b, s1, s2}, so, x, env, v)}({\{True: d2 => sym.chosen(s1, so, t, x, env, r, ht, v, u, lu, d2, e3 => K1.p2.fst(K1.Yes(Dr.Look.is_num(Dr.Tab.look(t, s1))), K1.Yes(Dr.Look.is_num(Dr.Tab.look(t, s2))), q(e3))); \{False: d2 => sym.chosen(s2, so, t, x, env, r, ht, v, w, lw, d2, e3 => K1.p2.snd(K1.Yes(Dr.Look.is_num(Dr.Tab.look(t, s1))), K1.Yes(Dr.Look.is_num(Dr.Tab.look(t, s2))), q(e3))); \{}}} : @c2: Bool -> @d2: R.Is(D.Sym.den(R.Cx.defs(x), r, R.K.pick(c2, s1, s2)), v) -> Chosen(so, Fl.Pick.atom(c2, u, w), x, env, v)}(c, dv))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @q2: Nu.Four.at(Dr.Tab.look(t, a), Dr.Tab.look(t, b), Dr.Tab.look(t, s1), Dr.Tab.look(t, s2), as) -> @k2: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v) -> O.Does(Dr.Pick.op(o, as), Dr.Node.pick{o, a, b, s1, s2}, so, x, env, v)}(Nu.four.at(a, b, s1, s2, t, as, e2), k))

# a pick that gives no number for sure
def pick.ok(+o: Nt.Rel, +a: Dr.Sym, +b: Dr.Sym, +s1: Dr.Sym, +s2: Dr.Sym, +so: Dr.Sort, +ns: K1.No(Nu.is_num(so)), +up: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, +hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pick{o, a, b, s1, s2}, so, up}, x, i, env, r, v), +k: R.Known(Dr.Node.pick{o, a, b, s1, s2}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.num([a, b], s, u => Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs))), x, env):
  +t = Dr.St.tab(s)
  -t2 = K1.Yes(Te.is_num.look(t, b))
  if.ok(Bool.and(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t)), u => Dr.St.build.got(Dr.Tab.atoms(t, [a, b, s1, s2]), s, i, Dr.Node.pick{o, a, b, s1, s2}, bs => Dr.Pick.op(o, bs)), x, env, +c =>
    (+t1 = nums.two(a, b, Nil{}, t, K1.and.l(Dr.Syms.are_nums([a, b], t), Dr.Tab.is_short(t), c)); pick.of(o, a, b, s1, s2, so, up, s, x, env, r, n, h, i, v, hi, e, he, k, K1.p2.fst(K1.Yes(Te.is_num.look(t, a)), K1.P2(t2, K1.Yes(True{})), t1),
      {\{Tuple: _ => \{Tuple: b2 => _ => b2; \{}}; \{}} : @h2: K1.P3(K1.Yes(Te.is_num.look(t, a)), t2, K1.Yes(True{})) -> t2}(t1),
      e2 => K1.ft(K1.P2(K1.Yes(Te.is_num.look(t, s1)), K1.Yes(Te.is_num.look(t, s2))), (%e2 : {_ == False{} : Bool}; ns)), pick.list(o, a, b, s1, s2, x, env, r, v, k))))
