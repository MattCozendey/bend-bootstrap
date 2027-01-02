# Drive: the table of a template is right where its block starts
# ==============================================================
#
# The block has bound the values that it gets, and the names of its template stand for what
# D.Tab.eval says. Each name is a value of the block, or a node of the names before it.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./tab_view.bend as Tv
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./val_pack.bend as Vp
import ./name_sort.bend as Ns
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ./tab_syms.bend as S
import ./tab_first.bend as Fi
# the laws of other packages that the proofs use are filled in these files
import ./val_num.bend as Vn
import ./val_words.bend as Vw
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/numop.bend as Q
import ./terms.bend as Te

# Values of a block
# -----------------

# the value j of env stands for v, which is no list, and is one of the values ys
def At(-E: D.Env, -env: Fl.Val, -j: Nat, -v: Cd.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, u => K1.P4({Fl.Val.at(env, j) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), v), K1.Yes(Ks.Val.is_term(v)), W.Le(W.own(v), W.cost(ys)))>

def not.con(+env: Fl.Val, +E: D.Env, +y: Cd.Val, +zs: Cd.Val, -G: Type, d: R.Is(D.Val.den(E, env), Cd.Val.con{y, zs}), h: K1.Yes(Fl.Val.is_term(env))) -> G:
  K1.ff(G, (%V.val.term(E, env, Cd.Val.con{y, zs}, d) : K1.Yes(_); h))

def env.at(ys: Cd.Val, env: Fl.Val, j: Nat, +E: D.Env, +v: Cd.Val, d: R.Is(D.Val.den(E, env), ys), +t: K1.Yes(Ks.Val.are_terms(ys)), h: R.Is(D.Rho.at(D.Rho.of(ys), j), v)) -> At(E, env, j, v, ys):
  match ys:
    case Cd.Val.con{+y, +zs}:
      match env:
        case Fl.Val.con{+a, +b}:
          match j:
            case 0n:
              +t1 = K1.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t)
              +e = {S.cons.at(D.Val.den(E, a), D.Val.den(E, b), y, zs, d) : K1.P2(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs))}
              +i = {K1.some.inj(Cd.Val, y, v, h) : {y == v : Cd.Val}}
              %i : At(E, env, 0n, _, ys)
              (a, ({==}, (K1.p2.fst(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs), e), (t1, A.le.to(W.own(y), Nat.add(W.one(y), W.cost(zs)), W.cost(Cd.Val.con{y, zs}), K1.le.trans(W.own(y), W.one(y), Nat.add(W.one(y), W.cost(zs)), W.one.le(y, t1), A.le.to(W.one(y), Nat.add(W.cost(zs), W.one(y)), Nat.add(W.one(y), W.cost(zs)), L1.le.up(W.cost(zs), W.one(y)), K1.add.comm(W.cost(zs), W.one(y)))), Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), Nat.add(W.one(y), W.cost(zs)), W.entry.add(y, W.own(y), W.cost(zs))))))))
            case 1n+i:
              {\{Tuple: u => \{Tuple: e2 => \{Tuple: d2 => \{Tuple: t2 => l => (u, (e2, (d2, (t2, K1.le.trans(W.own(v), W.cost(zs), W.cost(Cd.Val.con{y, zs}), l, A.le.to(W.cost(zs), Nat.add(W.one(y), W.cost(zs)), W.cost(Cd.Val.con{y, zs}), L1.le.up(W.one(y), W.cost(zs)), Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), Nat.add(W.one(y), W.cost(zs)), W.entry.add(y, W.own(y), W.cost(zs))))))))); \{}}; \{}}; \{}}; \{}} : @h2: At(E, b, i, v, zs) -> At(E, Fl.Val.con{a, b}, 1n+i, v, Cd.Val.con{y, zs})}(env.at(zs, b, i, E, v, K1.p2.snd(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs), S.cons.at(D.Val.den(E, a), D.Val.den(E, b), y, zs, d)), K1.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), h))
        case Fl.Val.nil{}:
          S.nil.con(At(E, env, j, v, ys), y, zs, d)
        case Fl.Val.odd{_}:
          K.no(At(E, env, j, v, ys), ys, d)
        case Fl.Val.lab{+k}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.rfl{}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.opq{}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.tup{+q, +a, +b}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.ctor{+k, +vs}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.nat{+n}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.u32{+z}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.word{+n, +w}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.fun{+f, +vs}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
        case Fl.Val.exp{+f, +vs}:
          not.con(env, E, y, zs, At(E, env, j, v, ys), d, {==})
    case Cd.Val.nil{}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.lab{+k}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.rfl{}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.opq{}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.tup{+q, +a, +b}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.exp{+f, +vs}:
      K.no(At(E, env, j, v, ys), v, h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.no(At(E, env, j, v, ys), v, h)

# Numbers
# -------

# Clean values
# ------------

def Clean(-v: Cd.Val) -> Data:
  K1.Yes(Ks.Val.is_clean(v))

def ent.clean(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> Clean(v):
  match e:
    case Dr.Ent{_, _, _, _}:
      (c, _) = h
      c

# a symbol that stands for no list stands for a value with no list inside
def sym.clean(s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val, +d: R.is.defs(x, r, s, v), c: K1.Yes(Ks.Val.is_term(v))) -> Clean(v):
  match s:
    case Dr.Sym.nam{+i}:
      ent.clean(Dr.Tab.at(t, i), x, i, env, r, v, N.tab.at(t, x, env, r, h, i, v, d))
    case Dr.Sym.imm{+u}:
      V.val.clean(R.Cx.env(x), u, v, V.val.imm(R.Cx.env(x), u, v, d), c)
    case Dr.Sym.con{+a, +b}:
      {N.cons.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => K1.Yes(Ks.Val.is_term(z)) -> Clean(z), v, d, y => z => i => j => k => K1.ff(Clean(Cd.Val.con{y, z}), k)) : K1.Yes(Ks.Val.is_term(v)) -> Clean(v)}(c)

def syms.clean(ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +xs: Cd.Val, +d: R.is.defs2(x, r, ss, xs), +c: K1.Yes(Ks.Val.are_terms(xs))) -> Clean(D.K.row(xs)):
  match ss:
    case Nil{}:
      %K1.some.inj(Cd.Val, Cd.Val.nil{}, xs, d) : Clean(D.K.row(_))
      {==}
    case Con{+s, +rest}:
      {N.cons.use(D.Sym.den(R.Cx.defs(x), r, s), R.den.defs(x, r, rest), z => K1.Yes(Ks.Val.are_terms(z)) -> Clean(D.K.row(z)), xs, d,
        y => z => i => j => +k => K1.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(z)), sym.clean(s, t, x, env, r, h, y, i, K1.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), k)), syms.clean(rest, t, x, env, r, h, z, j, K1.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), k))))
        : K1.Yes(Ks.Val.are_terms(xs)) -> Clean(D.K.row(xs))}(c)

def node.clean(nd: Dr.Node, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, d: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v)) -> Clean(v):
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => Clean(z), v, d, y => z => i => j => +k => K1.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(z), sym.clean(a, t, x, env, r, h, y, i, K1.and.l(Ks.Val.is_term(y), Ks.Val.is_term(z), k)), sym.clean(b, t, x, env, r, h, z, j, K1.and.r(Ks.Val.is_term(y), Ks.Val.is_term(z), k))))
    case Dr.Node.row{Con{+a, +as}}:
      S.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => Clean(z), v, d, zs => i => k => syms.clean(Con{a, as}, t, x, env, r, h, zs, i, k))
    case Dr.Node.ctor{+k0, +as}:
      Vk.ctor.use(k0, R.den.defs(x, r, as), z => Clean(z), v, d, zs => i => k => syms.clean(as, t, x, env, r, h, zs, i, k))
    case Dr.Node.fun{e, f, +vs}:
      S.map.use(R.den.defs(x, r, vs), z => Cd.Val.fun{e, f, z}, z => Clean(z), v, d, zs => i => {==})
    case Dr.Node.pap{k, e, +a}:
      S.map.use(D.Sym.den(R.Cx.defs(x), r, a), z => Cd.Val.pap{k, e, z}, z => Clean(z), v, d, zs => i => {==})
    case Dr.Node.exp{f, +vs}:
      S.map.use(R.den.defs(x, r, vs), z => Cd.Val.exp{f, z}, z => Clean(z), v, d, zs => i => {==})
    case Dr.Node.any{}:
      K.no(Clean(v), v, d)
    case Dr.Node.row{Nil{}}:
      K.no(Clean(v), v, d)
    case Dr.Node.norm{_}:
      K.no(Clean(v), v, d)
    case Dr.Node.view{_, _}:
      K.no(Clean(v), v, d)
    case Dr.Node.two{_, _, _}:
      K.no(Clean(v), v, d)
    case Dr.Node.part{_, _, _}:
      K.no(Clean(v), v, d)
    case Dr.Node.rest{_, _}:
      K.no(Clean(v), v, d)
    case Dr.Node.tail{_, _, _}:
      K.no(Clean(v), v, d)
    case Dr.Node.open{_}:
      K.no(Clean(v), v, d)
    case Dr.Node.prim{_, _, _}:
      K.no(Clean(v), v, d)
    case Dr.Node.pick{_, _, _, _, _}:
      K.no(Clean(v), v, d)

# Names that are not built
# ------------------------

def sort.eq(a: Dr.Sort, b: Dr.Sort, h: K1.Yes(Dr.Sort.is_eq(a, b))) -> {a == b : Dr.Sort}:
  match a b:
    case Dr.Sort.any{} Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{} Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{} Dr.Sort.data{}:
      {==}
    case Dr.Sort.num{+t} Dr.Sort.num{+u}:
      Equal.cong(Nt.Num, Dr.Sort, i => Dr.Sort.num{i}, t, u, Vn.num.eq(t, u, h))
    case Dr.Sort.any{} Dr.Sort.free{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.any{} Dr.Sort.data{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.any{} Dr.Sort.num{_}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.any{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.data{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.num{_}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.any{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.free{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.num{_}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.num{_} Dr.Sort.any{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.num{_} Dr.Sort.free{}:
      K1.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.num{_} Dr.Sort.data{}:
      K1.ff({a == b : Dr.Sort}, h)

# the sort of a constructor does not look at how many values the code has bound
def look.any(s: Dr.Sym, -es: Dr.Ix, -m: Nat, -n: Nat, -n2: Nat) -> {Dr.Tab.look(Dr.Tab{es, m, n}, s) == Dr.Tab.look(Dr.Tab{es, m, n2}, s) : Dr.Look}:
  match s:
    case Dr.Sym.nam{_}:
      {==}
    case Dr.Sym.imm{_}:
      {==}
    case Dr.Sym.con{_, _}:
      {==}

def sort.any(s: Nt.Special, as: List<&2, Dr.Sym>, +es: Dr.Ix, +m: Nat, +n: Nat, +n2: Nat) -> {Dr.Ctor.sort(s, as, Dr.Tab{es, m, n}) == Dr.Ctor.sort(s, as, Dr.Tab{es, m, n2}) : Dr.Sort}:
  match s as:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      %look.any(p, es, m, n, n2) : {Dr.Ctor.sort.succ(Dr.Tab.look(Dr.Tab{es, m, n}, p)) == Dr.Ctor.sort.succ(_) : Dr.Sort}
      {==}
    case Nt.Special.u32{} Con{+p, Nil{}}:
      %look.any(p, es, m, n, n2) : {Dr.Ctor.sort.u32(Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p))) == Dr.Ctor.sort.u32(Dr.Look.sort(_)) : Dr.Sort}
      {==}
    case Nt.Special.wcon{} Con{+b, Con{+p, Nil{}}}:
      -t2 = Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b))
      -t1 = Dr.Ctor.sort.word(t2, Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p)))
      %look.any(b, es, m, n, n2) : {t1 == Dr.Ctor.sort.word(Dr.Look.is_bool(_), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n2}, p))) : Dr.Sort}
      %look.any(p, es, m, n, n2) : {t1 == Dr.Ctor.sort.word(t2, Dr.Look.sort(_)) : Dr.Sort}
      {==}
    case Nt.Special.succ{} Nil{}:
      {==}
    case Nt.Special.succ{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.u32{} Nil{}:
      {==}
    case Nt.Special.u32{} Con{_, Con{_, _}}:
      {==}
    case Nt.Special.wcon{} Nil{}:
      {==}
    case Nt.Special.wcon{} Con{_, Nil{}}:
      {==}
    case Nt.Special.wcon{} Con{_, Con{_, Con{_, _}}}:
      {==}
    case Nt.Special.zero{} _:
      {==}
    case Nt.Special.wnil{} _:
      {==}
    case Nt.Special.none{} _:
      {==}

# the sort so of a name that is not built, whose node nd makes v of the names of a right table
def Sorts(so: Dr.Sort, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val) -> Data:
  R.Sorted(so, None{}, x, i, env, v)

def ff.Sorts(-x: R.Cx, -r2: D.Rho(), -env: Fl.Val, -v2: Cd.Val, e3: {False{} == True{} : Bool}) -> Sorts(Dr.Sort.data{}, x, D.Rho.length(r2), env, v2):
  K1.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r2), env, v2), e3)


# Entries
# -------

def none.ent(nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, -i: Nat, -env: Fl.Val, +r: D.Rho(), +r2: D.Rho(), +l: L.Less(r, r2), +v: Cd.Val, h: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), c: Clean(v), k: Sorts(so, x, i, env, v)) -> R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v):
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, nd, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.row{Con{+a, +as}}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, nd, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.ctor{+k0, +as}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, nd, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.fun{+q, +f, +vs}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, nd, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.pap{+k0, +q, +a}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, nd, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.exp{+f, +vs}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, nd, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.any{}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.row{Nil{}}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.norm{_}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.view{_, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.two{_, _, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.part{_, _, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.rest{_, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.tail{_, _, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.open{_}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.prim{_, _, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.pick{_, _, _, _, _}:
      K.no(R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v), v, h)

def loc.ent(+j: Nat, +so: Dr.Sort, +x: R.Cx, +i: Nat, +env: Fl.Val, -r: D.Rho(), +v: Cd.Val, +ys: Cd.Val, +w: Nat, m: R.Ever(x, w), l: W.Le(W.cost(ys), w), h: At(R.Cx.env(x), env, j, v, ys), f: K1.Yes(D.Sort.has(so, Fl.Val.at(env, j)))) ->
  R.EntOk(Te.Ent.loc(j, so), x, i, env, r, v):
  (+u, (+e, (+d, (t, n)))) = h
  (V.val.clean(R.Cx.env(x), u, v, d, t), ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j), Some{u}, e) : R.Is(D.Vals.den(_, R.Cx.env(x)), v); d), (Unit{},
    ({\{Dr.Sort.any: h3 => Unit{}; \{Dr.Sort.free: h3 => Unit{}; \{Dr.Sort.data: h3 => (%V.val.data(R.Cx.env(x), u, v, d) : {_ == True{} : Bool}; h3); \{Dr.Sort.num: +t2 => h3 => {\{Tuple: +z3 => \{Tuple: +a => \{Tuple: b => c => (z3, (a, (b, ((%c : {Fl.Val.at(env, j) == Some{_} : Maybe<&2, Fl.Val>}; e), {\{Nt.Number.nat: +n2 => l2 => (w, (m, K1.le.trans(Nat.double(n2), w, Nat.add(w, Nat.double(i)), K1.le.trans(Nat.double(n2), Nat.mul(4n, n2), w, W.le.from(Nat.double(n2), Nat.add(n2, n2), Nat.mul(4n, n2), Q.twice(n2), L1.le.sum(n2, n2, n2, Nat.mul(3n, n2), K1.le.refl(n2), A.le.to(n2, Nat.add(Nat.mul(2n, n2), n2), Nat.add(n2, Nat.mul(2n, n2)), L1.le.up(Nat.mul(2n, n2), n2), K1.add.comm(Nat.mul(2n, n2), n2)))), K1.le.trans(Nat.mul(4n, n2), W.own(D.K.nat(n2)), w, V.num.words(n2), l2)), A.le.to(w, Nat.add(Nat.double(i), w), Nat.add(w, Nat.double(i)), L1.le.up(Nat.double(i), w), K1.add.comm(Nat.double(i), w))))); \{Nt.Number.u32: _ => l2 => Unit{}; \{Nt.Number.word: _ => _ => l2 => Unit{}; \{}}}} : @z2: Nt.Number -> @l2: W.Le(W.own(D.K.num(z2)), w) -> R.Few(z2, x, i)}(z3, (%a : W.Le(W.own(_), w); K1.le.trans(W.own(v), W.cost(ys), w, n, l))))))); \{}}; \{}}; \{}} : @g2: Sigma<&2, &2, Nt.Number, z4 => K1.P3({v == D.K.num(z4) : Cd.Val}, K1.Yes(Nt.Num.is_eq(Nt.Num.of(z4), t2)), {u == Fl.Number.val(z4) : Fl.Val})> -> R.Sorted(Dr.Sort.num{t2}, Some{Fl.Atom.loc{j}}, x, i, env, v)}(By.maybe.of(Nt.Number, Fl.Val.number(u), m2 => @h2: K1.Yes(Nt.Number.has(m2, t2)) -> Sigma<&2, &2, Nt.Number, z => K1.P3({v == D.K.num(z) : Cd.Val}, K1.Yes(Nt.Num.is_eq(Nt.Num.of(z), t2)), {u == Fl.Number.val(z) : Fl.Val})>, e2 => h2 => K1.ff(Sigma<&2, &2, Nt.Number, z => K1.P3({v == D.K.num(z) : Cd.Val}, K1.Yes(Nt.Num.is_eq(Nt.Num.of(z), t2)), {u == Fl.Number.val(z) : Fl.Val})>, h2), +z => e2 => h2 => (+g = {V.val.is_number(u, z, e2) : {u == Fl.Number.val(z) : Fl.Val}}; (z, (K1.some.inj(Cd.Val, v, D.K.num(z), (%d : {_ == Some{D.K.num(z)} : Maybe<&2, Cd.Val>}; (%Equal.sym(Fl.Val, u, Fl.Number.val(z), g) : R.Is(D.Val.den(R.Cx.env(x), _), D.K.num(z)); V.val.number(R.Cx.env(x), z)))), (h2, g)))))(h3)); \{}}}}} : @so2: Dr.Sort -> @h3: K1.Yes(D.Sort.has(so2, Some{u})) -> R.Sorted(so2, Some{Fl.Atom.loc{j}}, x, i, env, v)}(so, (%e : K1.Yes(D.Sort.has(so, _)); f)), (Unit{}, Unit{})))))

# the last name stands for a
def last.any(+r: D.Rho(), +a: Maybe<&2, Cd.Val>, -i: Nat, e: {i == D.Rho.length(r) : Nat}) -> {D.Rho.at(D.Rho.snoc(r, a), i) == a : Maybe<&2, Cd.Val>}:
  %Equal.sym(Nat, i, D.Rho.length(r), e) : {D.Rho.at(D.Rho.snoc(r, a), _) == a : Maybe<&2, Cd.Val>}
  N.rho.last(r, a)

# Tables
# ------

# how many names there are
def names.length(+es: Dr.Ix, +m: Nat, -n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), -h: D.Yes.are_right(es, m, n)) -> {m == D.Rho.length(D.Ents.eval(kd, D.Ix.list(es, m), gs)) : Nat}:
  %Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, D.Ix.list(es, m), gs)), D.length.of2(es, m), P.eval.length(D.Ix.list(es, m), kd, gs)) : {m == _ : Nat}
  Tv.list.length(es, m)

def ents.right(+ix: Dr.Ix, m: Nat, +n: Nat, +x: R.Cx, +env: Fl.Val, +ys: Cd.Val, +w: Nat, +g: R.Ever(x, w), +l: W.Le(W.cost(ys), w), +d: R.is.den(x, env, ys), +t: K1.Yes(Ks.Val.are_terms(ys)), h: D.Yes.are_right(ix, m, n),
  f: K1.Yes(D.Ents.fit(D.Ix.list(ix, m), env))) -> R.EntsOk(D.Ix.list(ix, m), x, env, R.eval.defs(x, ix, m, ys)):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      +t5: Dr.Tab = Dr.Tab{ix, p, Fl.Val.length(env)}
      +t3 = D.Ix.list(ix, p)
      +t9 = P.eval.length(t3, R.Cx.defs(x), D.Rho.of(ys))
      +t1 = R.eval.defs(x, ix, p, ys)
      {Fi.right.use(Dr.Ix.get(ix, p), ix, p, n, e0 => n0 => K1.Yes(D.Ents.fit(Con{Tv.Entry(e0), t3}, env)) -> R.EntsOk(Con{Tv.Entry(e0), t3}, x, env, D.Ents.eval(R.Cx.defs(x), Con{Tv.Entry(e0), t3}, D.Rho.of(ys))), h,
        +j => +so => k => +f0 => (+r = t1; +a = D.Rho.at(D.Rho.of(ys), j); -t10 = D.Rho.snoc(r, a); +e = {Equal.sym(Nat, D.Rho.length(t1), D.length.of2(ix, p), t9) : {D.length.of2(ix, p) == D.Rho.length(t1) : Nat}}; ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(t10, D.length.of2(ix, p)), a, last.any(r, a, D.length.of2(ix, p), e)) : R.NameOk(_, Te.Ent.loc(j, so), x, D.length.of2(ix, p), env, t10); By.maybe(Cd.Val, a, a2 => @e2: {D.Rho.at(D.Rho.of(ys), j) == a2 : Maybe<&2, Cd.Val>} -> R.NameOk(a2, Te.Ent.loc(j, so), x, D.length.of2(ix, p), env, t10), e2 => Unit{}, +v => e2 => loc.ent(j, so, x, D.length.of2(ix, p), env, t10, v, ys, w, g, l, env.at(ys, env, j, R.Cx.env(x), v, d, t, e2), K1.and.l(D.Sort.has(so, Fl.Val.at(env, j)), D.Ents.fit(t3, env), f0)))({==})), N.ents.more(t3, x, env, r, a, L1.eq.le(D.length.of2(ix, p), D.Rho.length(r), e), ents.right(ix, p, j, x, env, ys, w, g, l, d, t, k, K1.and.r(D.Sort.has(so, Fl.Val.at(env, j)), D.Ents.fit(t3, env), f0))))),
        +nd => +so => s => +k => +f0 => (+t6 = names.length(ix, p, n, R.Cx.defs(x), D.Rho.of(ys), k); (+t4 = ents.right(ix, p, n, x, env, ys, w, g, l, d, t, k, f0); (+r2 = t1; +a3 = D.Node.den(R.Cx.defs(x), t1, nd); +t7 = D.Rho.snoc(r2, a3); +e4 = {Equal.sym(Nat, D.Rho.length(t1), D.length.of2(ix, p), t9) : {D.length.of2(ix, p) == D.Rho.length(t1) : Nat}}; ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(t7, D.length.of2(ix, p)), a3, last.any(r2, a3, D.length.of2(ix, p), e4)) : R.NameOk(_, Dr.Ent{None{}, nd, so, None{}}, x, D.length.of2(ix, p), env, t7); By.maybe(Cd.Val, a3, a22 => @+e22: {D.Node.den(R.Cx.defs(x), r2, nd) == a22 : Maybe<&2, Cd.Val>} -> R.NameOk(a22, Dr.Ent{None{}, nd, so, None{}}, x, D.length.of2(ix, p), env, t7), +e22 => Unit{}, +v2 => +e22 => none.ent(nd, so, x, D.length.of2(ix, p), env, r2, t7, N.less.snoc(r2, a3), v2, e22, node.clean(nd, t5, x, env, r2, (Fi.right.length(ix, p, n, k), (t6, ({==}, t4))), v2, e22), (%Equal.sym(Nat, D.length.of2(ix, p), D.Rho.length(r2), e4) : Sorts(so, x, _, env, v2); {\{Dr.Node.ctor: +k2 => +as => +so0 => e3 => d2 => (+t8 = Nt.Special.of(k2); (%Equal.sym(Dr.Sort, so0, Dr.Ctor.sort(t8, as, t5), (%sort.any(t8, as, ix, p, n, Fl.Val.length(env)) : {so0 == _ : Dr.Sort}; %P.ctor.sort(k2, as, so0, Dr.Tab{ix, p, n}) : {so0 == _ : Dr.Sort}; sort.eq(so0, Dr.Node.sort(Dr.Node.ctor{k2, as}, so0, Dr.Tab{ix, p, n}), e3))) : Sorts(_, x, D.Rho.length(r2), env, v2); Vk.ctor.use(k2, R.den.defs(x, r2, as), z => Sorts(Dr.Ctor.sort(t8, as, t5), x, D.Rho.length(r2), env, z), v2, d2, zs => i => t2 => Ns.ctor.claim(t8, as, t5, x, env, r2, (Fi.right.length(ix, p, n, k), (t6, ({==}, t4))), k2, Vp.special.named(k2), zs, i)))); \{Dr.Node.tup: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w315 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w315}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.row: _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w316 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w316}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.fun: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w317 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w317}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.pap: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w318 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w318}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.exp: _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w319 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w319}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.any: \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w320 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w320}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.norm: _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w321 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w321}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.view: _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w322 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w322}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.two: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w323 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w323}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.part: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w324 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w324}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.rest: _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w325 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w325}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.tail: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w326 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w326}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.open: _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w327 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w327}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.prim: _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w328 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w328}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{Dr.Node.pick: _ => _ => _ => _ => _ => \{Dr.Sort.any: e3 => d2 => Unit{}; \{Dr.Sort.free: e3 => d2 => Unit{}; \{Dr.Sort.data: e3 => d2 => ff.Sorts(x, r2, env, v2, e3); \{Dr.Sort.num: w329 => e3 => d2 => K1.ff(Sorts(Dr.Sort.num{w329}, x, D.Rho.length(r2), env, v2), e3); \{}}}}}; \{}}}}}}}}}}}}}}}}} : @nd2: Dr.Node -> @so2: Dr.Sort -> @e3: K1.Yes(Dr.Sort.is_eq(so2, Dr.Node.sort(nd2, so2, Dr.Tab{ix, p, n}))) -> @d2: R.Is(D.Node.den(R.Cx.defs(x), r2, nd2), v2) -> Sorts(so2, x, D.Rho.length(r2), env, v2)}(nd, so, s, e22))))({==})), N.ents.more(t3, x, env, r2, a3, L1.eq.le(D.length.of2(ix, p), D.Rho.length(r2), e4), t4))))))
        : K1.Yes(D.Ents.fit(D.Ix.list(ix, 1n+p), env)) -> R.EntsOk(D.Ix.list(ix, 1n+p), x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, 1n+p), D.Rho.of(ys)))}(f)
