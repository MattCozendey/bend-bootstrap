# Drive: names for pairs
# ======================
#
# A pair becomes a constructor when its first component is a label and the second one a
# row of fields: a constant, the name that a case took apart, or a new name. Else it is a
# row or a pair, with a new name.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as N
import ./val_fields.bend as F
import ./val_den.bend as Vd
import ./val_imm.bend as Vi
import ./val_pack.bend as P
import ./act_spec.bend as A
import ./name_eq.bend as Q
import ./name_const.bend as C
import ./name_sort.bend as S
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ./code_sym.bend as Scode_s
import ../../Build/proofs/terms.bend as Te
import ./terms.bend as Te2

# More names
# ----------

def append.nil(r: D.Rho()) -> {r == List.append(&2, Maybe<&2, Cd.Val>, r, Nil{}) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+a, +s}:
      %append.nil(s) : {Con{a, s} == Con{a, _} : D.Rho()}
      {==}

def append.assoc(r: D.Rho(), +p: D.Rho(), +q: D.Rho()) ->
  {List.append(&2, Maybe<&2, Cd.Val>, List.append(&2, Maybe<&2, Cd.Val>, r, p), q) == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, p, q)) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+a, +s}:
      %append.assoc(s, p, q) : {Con{a, List.append(&2, Maybe<&2, Cd.Val>, List.append(&2, Maybe<&2, Cd.Val>, s, p), q)} == Con{a, _} : D.Rho()}
      {==}

def grown.refl(+r: D.Rho()) -> R.Grown(r, r):
  (Nil{}, append.nil(r))

def grown.snoc(+r: D.Rho(), +y: Maybe<&2, Cd.Val>) -> R.Grown(r, D.Rho.snoc(r, y)):
  ([y], Tn.rho.snoc.append(r, y))

def grown.trans(+r: D.Rho(), +p: D.Rho(), -q: D.Rho(), a: R.Grown(r, p), b: R.Grown(p, q)) -> R.Grown(r, q):
  (+s, e) = a
  (+z, g) = b
  (List.append(&2, Maybe<&2, Cd.Val>, s, z), (%append.assoc(r, s, z) : {q == _ : D.Rho()}; %e : {q == List.append(&2, Maybe<&2, Cd.Val>, _, z) : D.Rho()}; g))

# a new name for the node nd, which stands for v
def node.makes(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +nd: Dr.Node, +so: Dr.Sort, +v: Cd.Val, c: K1.Yes(Ks.Val.is_clean(v)), b: R.Node.says(nd),
  k: R.Known(nd, R.Cx.env(x), env, D.Rho.snoc(r, Some{v}), v), s: R.Sorted(so, None{}, x, D.Rho.length(r), env, v)) -> A.Makes(Dr.Tab.node(t, nd, so), x, env, r, v):
  match t:
    case Dr.Tab{+es, +m, +n}:
      (_, h1) = h
      (e, _) = h1
      +p = D.Rho.snoc(r, Some{v})
      (p, (grown.snoc(r, Some{v}), (T.tab.add(t, x, env, r, h, Dr.Ent{None{}, nd, so, None{}}, v, (c, (b, (k, (s, (Unit{}, Unit{})))))),
        (%Equal.sym(Nat, m, D.Rho.length(r), e) : R.Is(D.Rho.at(p, _), v); Tn.rho.last(r, Some{v})))))

# a symbol of the same table
def same.makes(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +s: Dr.Sym, -v: Cd.Val, q: R.is.defs(x, r, s, v)) -> A.Makes(Dr.Named{s, t}, x, env, r, v):
  (r, (grown.refl(r), (h, q)))

# Values
# ------

def is.same(-m: Maybe<&2, Cd.Val>, +y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(m, z)) -> {y == z : Cd.Val}:
  K1.some.inj(Cd.Val, y, z, (%a : {_ == Some{z} : Maybe<&2, Cd.Val>}; b))

# Rows and labels
# ---------------

def row.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Row.den(m), x), f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+t: K1.Yes(Ks.Val.are_terms(ys)) -> G(D.K.row(ys))) -> G(x):
  match m:
    case Some{+ys}:
      K.when.use(Ks.Val.are_terms(ys), u => Some{D.K.row(ys)}, G(x), x, h, t => e => K.is.use(D.K.row(ys), G, x, e, f(ys, {==}, t)))
    case None{}:
      K.no.use(G(x), x, h)

def row.mk(-m: Maybe<&2, Cd.Val>, -ys: Cd.Val, a: R.Is(m, ys), t: K1.Yes(Ks.Val.are_terms(ys))) -> R.Is(D.Row.den(m), D.K.row(ys)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{ys}, a) : R.Is(D.Row.den(_), D.K.row(ys))
  %Equal.sym(Bool, Ks.Val.are_terms(ys), True{}, t) : R.Is(D.Maybe.when(_, u => Some{D.K.row(ys)}), D.K.row(ys))
  {==}

# m has the symbols of the fields whose pairs v is
def Row.is(m: Maybe<&2, List<&2, Dr.Sym>>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -v: Cd.Val) -> Data:
  match m:
    case Some{as}:
      Sigma<&2, &2, Cd.Val, ys => K1.P3(R.Is(D.Syms.den(kd, r, as), ys), K1.Yes(Ks.Val.are_terms(ys)), {v == D.K.row(ys) : Cd.Val})>
    case None{}:
      Unit

# u is the label that m says
def Label.is(m: Maybe<&2, List<&2, Word(8n)>>, -u: Cd.Val) -> Data:
  match m:
    case Some{k}:
      {u == Cd.Val.lab{k} : Cd.Val}
    case None{}:
      Unit

def look.label(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(l, s, x, env, r, v)) -> Label.is(Dr.Look.label(l), v):
  match l:
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, _}:
      Unit{}
    case Dr.Look.imm{Fl.Val.lab{+k}}:
      Equal.sym(Cd.Val, Cd.Val.lab{k}, v, K1.some.inj(Cd.Val, Cd.Val.lab{k}, v, h))
    case Dr.Look.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.opq{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.nat{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.u32{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.odd{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.nil{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      Unit{}

# Old names
# ---------

# the number z is a constructor of terms, whose pairs have the quantity Q1
def num.ctor(z: Nt.Number) -> Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, ys => K1.P2({D.K.num(z) == D.K.ctor(k, ys) : Cd.Val}, K1.Yes(Ks.Val.are_terms(ys)))>>:
  match z:
    case Nt.Number.nat{0n}:
      (Nt.Name.zero(), (Cd.Val.nil{}, ({==}, {==})))
    case Nt.Number.nat{1n+ +n}:
      (Nt.Name.succ(), (D.K.one(D.K.nat(n)), ({==}, K1.and.i(Ks.Val.is_term(D.K.nat(n)), True{}, Vd.nat.term(n), {==}))))
    case Nt.Number.u32{U32{+w}}:
      (Nt.Name.u32(), (D.K.one(D.K.word(32n, w)), ({==}, K1.and.i(Ks.Val.is_term(D.K.word(32n, w)), True{}, Vd.word.term(32n, w), {==}))))
    case Nt.Number.word{0n, _}:
      (Pg.Program.name.wnil(), (Cd.Val.nil{}, ({==}, {==})))
    case Nt.Number.word{1n+ +n, WCon{+b, +w}}:
      (Pg.Program.name.wcon(), (Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(n, w))}, ({==}, K1.and.i(Ks.Val.is_term(D.K.word(n, w)), True{}, Vd.word.term(n, w), {==}))))

def Ctor.name(c: Maybe<&2, R.Ctor>, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match c:
    case Some{R.Ctor{k, _}}:
      k
    case None{}:
      d

def Ctor.rest(c: Maybe<&2, R.Ctor>) -> Cd.Val:
  match c:
    case Some{R.Ctor{_, t}}:
      t
    case None{}:
      Cd.Val.nil{}

def syms.same(+kd: List<&2, Cd.Def>, +r: D.Rho(), +as: List<&2, Dr.Sym>, +bs: List<&2, Dr.Sym>, +ys: Cd.Val, -zs: Cd.Val, e: {as == bs : List<&2, Dr.Sym>}, a: R.Is(D.Syms.den(kd, r, as), ys), b: R.Is(D.Syms.den(kd, r, bs), zs)) -> {ys == zs : Cd.Val}:
  is.same(D.Syms.den(kd, r, bs), ys, zs, (%e : R.Is(D.Syms.den(kd, r, _), ys); a), b)

# a name whose entry is the constructor k with the fields as stands for it
def ent.same(e: Dr.Ent, +x: R.Cx, -i: Nat, -env: Fl.Val, +r: D.Rho(), +w: Cd.Val, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.is.defs2(x, r, as, ys), +b: K1.Yes(Dr.Ctor.same(e, k, as)),
  h: R.EntOk(e, x, i, env, r, w)) -> {w == D.K.ctor(k, ys) : Cd.Val}:
  match e:
    case Dr.Ent{_, Dr.Node.ctor{+l, +bs}, _, _}:
      (_, h1) = h
      (_, h2) = h1
      (c, _) = h2
      K.ctor.use(l, R.den.defs(x, r, bs), v => {v == D.K.ctor(k, ys) : Cd.Val}, w, c, zs => a => t2 => (%K.same.eq(k, l, Bo.then.l(Nm.Name.same(k, l), u => Dr.Syms.is_eq(as, bs), b)) : {D.K.ctor(_, zs) == D.K.ctor(k, ys) : Cd.Val}; (%Equal.sym(Cd.Val, ys, zs, syms.same(R.Cx.defs(x), r, as, bs, ys, zs, Q.syms.eq(as, bs, Bo.then.r(Nm.Name.same(k, l), u => Dr.Syms.is_eq(as, bs), b)), d, a)) : {D.K.ctor(k, zs) == D.K.ctor(k, _) : Cd.Val}; {==})))
    case Dr.Ent{+at, Dr.Node.view{+l, +bs}, Dr.Sort.num{+t}, _}:
      (_, h1) = h
      (_, h2) = h1
      (c, h3) = h2
      (g, _) = h3
      {\{Tuple: +z => e4 => {\{Tuple: +j => \{Tuple: +zs3 => (-t3 = Cd.Val.fields(List.length(&2, Dr.Sym, bs), D.K.row(zs3)); (-t1 = D.K.ctor(j, zs3); \{Tuple: e3 => +t0 => \{Tuple: g3 => _ => \{Tuple: +xs2 => \{Tuple: a2 => v2 => (+q = {Equal.trans(Cd.Val, w, D.K.num(z), t1, g3, e3) : {w == t1 : Cd.Val}}; Equal.trans(Cd.Val, w, D.K.ctor(l, xs2), D.K.ctor(k, ys), Equal.trans(Cd.Val, w, t1, D.K.ctor(l, xs2), q, {\{Tuple: +u2 => \{Tuple: +e2 => f => (+g2 = {Equal.cong(Maybe<&2, R.Ctor>, Cd.Val, c3 => Ctor.rest(c3), Some{R.Ctor{j, D.K.row(zs3)}}, Some{R.Ctor{l, u2}}, e2) : {D.K.row(zs3) == u2 : Cd.Val}}; +f2 = {(%Equal.sym(Cd.Val, D.K.row(zs3), u2, g2) : R.Is(Cd.Val.fields(List.length(&2, Dr.Sym, bs), _), xs2); f) : R.Is(t3, xs2)}; %e2 : {t1 == D.K.ctor(Ctor.name(_, j), xs2) : Cd.Val}; %is.same(t3, zs3, xs2, (%Equal.sym(Nat, List.length(&2, Dr.Sym, bs), F.Val.length(zs3), V.fields.one(List.length(&2, Dr.Sym, bs), F.Val.length(zs3), D.K.row(zs3), xs2, zs3, f2, F.row.fields(zs3, t0))) : R.Is(Cd.Val.fields(_, D.K.row(zs3)), zs3); F.row.fields(zs3, t0)), f2) : {t1 == D.K.ctor(j, _) : Cd.Val}; {==}); \{}}; \{}} : @h22: R.View(t1, l, List.length(&2, Dr.Sym, bs), xs2) -> {t1 == D.K.ctor(l, xs2) : Cd.Val}}((%q : R.View(_, l, List.length(&2, Dr.Sym, bs), xs2); v2))), (%K.same.eq(k, l, Bo.then.l(Nm.Name.same(k, l), u3 => Dr.Syms.is_eq(as, bs), b)) : {D.K.ctor(_, xs2) == D.K.ctor(k, ys) : Cd.Val}; (%Equal.sym(Cd.Val, ys, xs2, syms.same(R.Cx.defs(x), r, as, bs, ys, xs2, Q.syms.eq(as, bs, Bo.then.r(Nm.Name.same(k, l), u3 => Dr.Syms.is_eq(as, bs), b)), d, a2)) : {D.K.ctor(k, xs2) == D.K.ctor(k, _) : Cd.Val}; {==})))); \{}}; \{}}; \{}}; \{}})); \{}}; \{}} : @c4: Sigma<&2, &2, List<&2, Word(8n)>, j2 => Sigma<&2, &2, Cd.Val, zs2 => K1.P2({D.K.num(z) == D.K.ctor(j2, zs2) : Cd.Val}, K1.Yes(Ks.Val.are_terms(zs2)))>> -> @n2: K1.P2({w == D.K.num(z) : Cd.Val}, N.Of(z, t)) -> @h32: Sigma<&2, &2, Cd.Val, xs3 => K1.P2(R.is.defs2(x, r, bs, xs3), R.View(w, l, List.length(&2, Dr.Sym, bs), xs3))> -> {w == D.K.ctor(k, ys) : Cd.Val}}(num.ctor(z), e4, c); \{}} : @n3: S.Says(Dr.Sort.num{t}, w) -> {w == D.K.ctor(k, ys) : Cd.Val}}(S.sorted.kind(Dr.Sort.num{t}, at, x, i, env, w, g))
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.any{}, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.free{}, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.data{}, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.any{}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.row{_}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.norm{_}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.exp{_, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.rest{_, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.open{_}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.pick{_, _, _, _, _}, _, _}:
      K1.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)

# the name m, if any, stands for v
def Old.is(m: Maybe<&2, Nat>, -r: D.Rho(), -v: Cd.Val) -> Data:
  match m:
    case Some{i}:
      R.Is(D.Rho.at(r, i), v)
    case None{}:
      Unit

# the constructor k with the fields as
def ctor.named(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.is.defs2(x, r, as, ys),
  tt: K1.Yes(Ks.Val.are_terms(ys)), c: K1.Yes(Ks.Val.is_clean(D.K.row(ys)))) -> A.Makes(Dr.Ctor.named(t, k, as), x, env, r, D.K.ctor(k, ys)):
  +t1 = D.K.ctor(k, ys)
  By.maybe.of(Fl.Val, Maybe.bind(&2, Fl.Val, Fl.Val, Dr.Syms.vals(as), vs => Fc.Val.flat(Fl.Val.pack(k, vs))), v => A.Makes(Dr.Ctor.named.if(v, t, k, as), x, env, r, t1), e => By.maybe(Nat, Dr.Ctor.old(t, k, as), m => @o: Old.is(m, r, t1) -> A.Makes(Dr.Ctor.named.of(m, t, k, as), x, env, r, t1), o => (+p = D.Rho.snoc(r, Some{t1}); node.makes(t, x, env, r, h, Dr.Node.ctor{k, as}, Dr.Ctor.sort(Nt.Special.of(k), as, t), t1, c, Unit{}, K.ctor.mk(k, R.den.defs(x, p, as), ys, T.syms.grow(R.Cx.defs(x), r, p, grown.snoc(r, Some{t1}), as, ys, d), tt), S.ctor.claim(Nt.Special.of(k), as, t, x, env, r, h, k, P.special.named(k), ys, d))), i => o => same.makes(t, x, env, r, h, Dr.Sym.nam{i}, t1, o))({\{Nil: d2 => Unit{}; \{Con: \{Dr.Sym.imm: _ => _ => d2 => Unit{}; \{Dr.Sym.con: _ => _ => _ => d2 => Unit{}; \{Dr.Sym.nam: +i2 => +rest => +d2 => K.con.use(D.Rho.at(r, i2), R.den.defs(x, r, rest), zs => Old.is(Dr.Ctor.old(t, k, Con{Dr.Sym.nam{i2}, rest}), r, t1), ys, d2, y => z => a => b => {\{None: n2 => Unit{}; \{Some: +p2 => \{Tuple: +w2 => +q => By.bool(Dr.Ctor.same(Dr.Tab.at(t, p2), k, Con{Dr.Sym.nam{i2}, rest}), same => @h22: (@e3: K1.Yes(same) -> R.Is(D.Rho.at(r, p2), t1)) -> Old.is(Dr.Ctor.old.if(same, p2), r, t1), h22 => h22({==}), h22 => Unit{})(b2 => (%ent.same(Dr.Tab.at(t, p2), x, p2, env, r, w2, k, Con{Dr.Sym.nam{i2}, rest}, ys, d2, b2, T.tab.at(t, x, env, r, h, p2, w2, q)) : R.Is(D.Rho.at(r, p2), _); q)); \{}}; \{}}} : @up2: Maybe<&2, Nat> -> @n2: R.Up(up2, r) -> Old.is(Dr.Ctor.old.of(up2, t, k, Con{Dr.Sym.nam{i2}, rest}), r, t1)}(Dr.Ent.up(Dr.Tab.at(t, i2)), {\{Dr.Ent: _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: n => _ => n; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @e2: Dr.Ent -> @h5: R.EntOk(e2, x, i2, env, r, y) -> R.Up(Dr.Ent.up(e2), r)}(Dr.Tab.at(t, i2), T.tab.at(t, x, env, r, h, i2, y, a)))); \{}}}}; \{}}} : @+as2: List<&2, Dr.Sym> -> @+d2: R.is.defs2(x, r, as2, ys) -> Old.is(Dr.Ctor.old(t, k, as2), r, t1)}(as, d)), +w => e => same.makes(t, x, env, r, h, Dr.Sym.imm{w}, t1, {\{Tuple: +vs3 => \{Tuple: e4 => g => C.flat.pack(k, vs3, R.Cx.defs(x), w, ys, g, (%C.syms.vals(as, R.Cx.defs(x), r, vs3, e4) : R.Is(_, ys); d)); \{}}; \{}} : @b3: Sigma<&2, &2, Fl.Val, vs4 => K1.P2({Dr.Syms.vals(as) == Some{vs4} : Maybe<&2, Fl.Val>}, {Fc.Val.flat(Fl.Val.pack(k, vs4)) == Some{w} : Maybe<&2, Fl.Val>})> -> R.Is(D.Imm.den(R.Cx.defs(x), w), t1)}(By.maybe(Fl.Val, Dr.Syms.vals(as), m2 => @h2: {Maybe.bind(&2, Fl.Val, Fl.Val, m2, vs2 => Fc.Val.flat(Fl.Val.pack(k, vs2))) == Some{w} : Maybe<&2, Fl.Val>} -> Sigma<&2, &2, Fl.Val, vs2 => K1.P2({m2 == Some{vs2} : Maybe<&2, Fl.Val>}, {Fc.Val.flat(Fl.Val.pack(k, vs2)) == Some{w} : Maybe<&2, Fl.Val>})>, h2 => K1.none.some(Fl.Val, Sigma<&2, &2, Fl.Val, vs2 => K1.P2({None{} == Some{vs2} : Maybe<&2, Fl.Val>}, {Fc.Val.flat(Fl.Val.pack(k, vs2)) == Some{w} : Maybe<&2, Fl.Val>})>, w, h2), vs2 => h2 => (vs2, ({==}, h2)))(e))))

# the pair of a and of the row as
def row.named(m: Maybe<&2, List<&2, Word(8n)>>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +u: Cd.Val, ha: R.is.defs(x, r, a, u), l: Label.is(m, u),
  +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.is.defs2(x, r, as, ys), tu: K1.Yes(Ks.Val.is_term(u)), tt: K1.Yes(Ks.Val.are_terms(ys)), cu: K1.Yes(Ks.Val.is_clean(u)), c: K1.Yes(Ks.Val.is_clean(D.K.row(ys)))) ->
  A.Makes(Dr.Row.named(m, t, a, as), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, u, D.K.row(ys)}):
  match m:
    case Some{+j}:
      %Equal.sym(Cd.Val, u, Cd.Val.lab{j}, l) : A.Makes(Dr.Ctor.named(t, j, as), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, _, D.K.row(ys)})
      ctor.named(t, x, env, r, h, j, as, ys, d, tt, c)
    case None{}:
      +v = {Cd.Val.tup{Bk.Quan.Q1{}, u, D.K.row(ys)} : Cd.Val}
      +p = D.Rho.snoc(r, Some{v})
      +kd = R.Cx.defs(x)
      node.makes(t, x, env, r, h, Dr.Node.row{Con{a, as}}, Dr.Sort.any{}, v, K1.and.i(Ks.Val.is_clean(u), Ks.Val.is_clean(D.K.row(ys)), cu, c), Unit{},
        row.mk(D.Syms.den(kd, p, Con{a, as}), Cd.Val.con{u, ys}, Scode_s.con.mk(D.Sym.den(kd, p, a), D.Syms.den(kd, p, as), u, ys, T.sym.grow(kd, r, p, grown.snoc(r, Some{v}), a, u, ha), T.syms.grow(kd, r, p, grown.snoc(r, Some{v}), as, ys, d)),
          K1.and.i(Ks.Val.is_term(u), Ks.Val.are_terms(ys), tu, tt)), Unit{})

# a pair that is no constructor
def tup.named(+q: Bk.Quan, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +b: Dr.Sym, +u: Cd.Val, +v: Cd.Val, ha: R.is.defs(x, r, a, u), hb: R.is.defs(x, r, b, v),
  ta: K1.Yes(Ks.Val.is_term(u)), tb: K1.Yes(Ks.Val.is_term(v)), ca: K1.Yes(Ks.Val.is_clean(u)), cb: K1.Yes(Ks.Val.is_clean(v))) -> A.Makes(Dr.Tab.node(t, Dr.Node.tup{q, a, b}, Dr.Sort.any{}), x, env, r, Cd.Val.tup{q, u, v}):
  +w = {Cd.Val.tup{q, u, v} : Cd.Val}
  +p = D.Rho.snoc(r, Some{w})
  +kd = R.Cx.defs(x)
  node.makes(t, x, env, r, h, Dr.Node.tup{q, a, b}, Dr.Sort.any{}, w, K1.and.i(Ks.Val.is_clean(u), Ks.Val.is_clean(v), ca, cb), Unit{},
    K.pair.mk(q, D.Sym.den(kd, p, a), D.Sym.den(kd, p, b), u, v, T.sym.grow(kd, r, p, grown.snoc(r, Some{w}), a, u, ha), T.sym.grow(kd, r, p, grown.snoc(r, Some{w}), b, v, hb),
      K1.and.i(Ks.Val.is_term(u), Ks.Val.is_term(v), ta, tb)), Unit{})

def sym.clean(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +s: Dr.Sym, +v: Cd.Val, e: R.is.defs(x, r, s, v), c: K1.Yes(Ks.Val.is_term(v))) -> K1.Yes(Ks.Val.is_clean(v)):
  {\{Dr.Look.imm: +u => h3 => V.val.clean(R.Cx.env(x), u, v, V.val.imm(R.Cx.env(x), u, v, h3), c); \{Dr.Look.nam: _ => \{Dr.Ent: _ => _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: c2 => _ => c2; \{}}; \{}}; \{}}; \{}}; \{Dr.Look.con: _ => _ => \{Tuple: y => \{Tuple: z => \{Tuple: e2 => _ => K1.ff(K1.Yes(Ks.Val.is_clean(v)), (%e2 : {Ks.Val.is_term(_) == True{} : Bool}; c)); \{}}; \{}}; \{}}; \{}}}} : @l2: Dr.Look -> @h3: T.Look.is(l2, s, x, env, r, v) -> K1.Yes(Ks.Val.is_clean(v))}(Dr.Tab.look(t, s), Tn.look(s, t, x, env, r, h, v, e))

# the pair of a and b
def named(+q: Bk.Quan, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +b: Dr.Sym, +u: Cd.Val, +v: Cd.Val, +ha: R.is.defs(x, r, a, u), +hb: R.is.defs(x, r, b, v),
  +ta: K1.Yes(Ks.Val.is_term(u)), +tb: K1.Yes(Ks.Val.is_term(v))) -> A.Makes(Dr.Pair.named(q, t, a, b), x, env, r, Cd.Val.tup{q, u, v}):
  match q:
    case Bk.Quan.Q1{}:
      +t1 = D.Env.defs(R.Cx.env(x))
      {\{None: w3 => tup.named(Bk.Quan.Q1{}, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, sym.clean(t, x, env, r, h, a, u, ha, ta), sym.clean(t, x, env, r, h, b, v, hb, tb)); \{Some: +as3 => \{Tuple: +ys2 => \{Tuple: d => \{Tuple: tt => e2_c => (+e2 = {e2_c : {v == D.K.row(ys2) : Cd.Val}}; (%Equal.sym(Cd.Val, v, D.K.row(ys2), e2) : A.Makes(Dr.Row.named(Dr.Look.label(Dr.Tab.look(t, a)), t, a, as3), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, u, _}); row.named(Dr.Look.label(Dr.Tab.look(t, a)), t, x, env, r, h, a, u, ha, look.label(Dr.Tab.look(t, a), a, x, env, r, u, Tn.look(a, t, x, env, r, h, u, ha)), as3, ys2, d, ta, tt, sym.clean(t, x, env, r, h, a, u, ha, ta), (%e2 : K1.Yes(Ks.Val.is_clean(_)); sym.clean(t, x, env, r, h, b, v, hb, tb))))); \{}}; \{}}; \{}}; \{}}} : @m2: Maybe<&2, List<&2, Dr.Sym>> -> @w3: Row.is(m2, R.Cx.defs(x), r, v) -> A.Makes(Dr.Pair.named.of(m2, t, a, b), x, env, r, Te2.tup.Q1(u, v))}(Dr.Look.row(Dr.Tab.look(t, b)), {\{Dr.Look.con: _ => _ => h6 => Unit{}; \{Dr.Look.imm: \{Fl.Val.lab: +k => h6 => By.bool.of(Te.is_eq.unit(k), ok2 => Row.is(Dr.Row.short(ok2, Nil{}), R.Cx.defs(x), r, v), e => (Cd.Val.nil{}, ({==}, ({==}, (%K.name.eq(k, Pg.Program.name.unit(), e) : {v == Cd.Val.lab{_} : Cd.Val}; Equal.sym(Cd.Val, Cd.Val.lab{k}, v, K1.some.inj(Cd.Val, Cd.Val.lab{k}, v, h6)))))), e => Unit{}); \{Fl.Val.rfl: h6 => Unit{}; \{Fl.Val.opq: h6 => Unit{}; \{Fl.Val.tup: _ => _ => _ => h6 => Unit{}; \{Fl.Val.ctor: _ => _ => h6 => Unit{}; \{Fl.Val.nat: _ => h6 => Unit{}; \{Fl.Val.u32: _ => h6 => Unit{}; \{Fl.Val.word: _ => _ => h6 => Unit{}; \{Fl.Val.odd: _ => h6 => Unit{}; \{Fl.Val.fun: _ => _ => h6 => Unit{}; \{Fl.Val.exp: _ => _ => h6 => Unit{}; \{Fl.Val.nil: h6 => Unit{}; \{Fl.Val.con: _ => _ => h6 => Unit{}; \{}}}}}}}}}}}}}}; \{Dr.Look.nam: _ => \{Dr.Ent: _ => \{Dr.Node.row: +as => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: k => _ => By.bool(Nat.is_lt(List.length(&2, Dr.Sym, as), 15n), ok => Row.is(Dr.Row.short(ok, as), R.Cx.defs(x), r, v), {\{Nil: h5 => K.no.use(Row.is(Some{Nil{}}, t1, r, v), v, h5); \{Con: +a2 => +rest => h5 => row.use(D.Syms.den(t1, r, Con{a2, rest}), y => Row.is(Some{Con{a2, rest}}, t1, r, y), v, h5, ys => b2 => t2 => (ys, (b2, (t2, {==})))); \{}}} : @as2: List<&2, Dr.Sym> -> @h5: R.Known(Dr.Node.row{as2}, R.Cx.env(x), env, r, v) -> Row.is(Some{as2}, t1, r, v)}(as, k), Unit{}); \{}}; \{}}; \{}}; \{}}; \{}}; \{Dr.Node.any: _ => _ => h6 => Unit{}; \{Dr.Node.tup: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.ctor: _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.norm: _ => _ => _ => h6 => Unit{}; \{Dr.Node.view: _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.two: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.fun: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.pap: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.exp: _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.part: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.rest: _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.tail: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.open: _ => _ => _ => h6 => Unit{}; \{Dr.Node.prim: _ => _ => _ => _ => _ => h6 => Unit{}; \{Dr.Node.pick: _ => _ => _ => _ => _ => _ => _ => h6 => Unit{}; \{}}}}}}}}}}}}}}}}}; \{}}; \{}}}} : @l2: Dr.Look -> @h6: T.Look.is(l2, b, x, env, r, v) -> Row.is(Dr.Look.row(l2), R.Cx.defs(x), r, v)}(Dr.Tab.look(t, b), Tn.look(b, t, x, env, r, h, v, hb)))
    case Bk.Quan.Q0{}:
      tup.named(q, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, sym.clean(t, x, env, r, h, a, u, ha, ta), sym.clean(t, x, env, r, h, b, v, hb, tb))
    case Bk.Quan.Q2{}:
      tup.named(q, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, sym.clean(t, x, env, r, h, a, u, ha, ta), sym.clean(t, x, env, r, h, b, v, hb, tb))

def A.pair.named(t, x, env, r, h, q, a, b, u, v, ha, hb, ta, tb):
  named(q, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb)
