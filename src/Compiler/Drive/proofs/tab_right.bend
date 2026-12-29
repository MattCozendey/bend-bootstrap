# Drive: the table of a template is right where its block starts
# ==============================================================
#
# The block has bound the values that it gets, and the names of its template stand for what
# D.Tab.eval says. Each name is a value of the block, or a node of the names before it.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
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

# Values of a block
# -----------------

# the value j of env stands for v, which is no list, and is one of the values ys
def At(-E: D.Env, -env: Fl.Val, -j: Nat, -v: Cd.Val, -ys: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, u => R.P4({Fl.Val.at(env, j) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), v), R.True(Ks.Val.is_term(v)), W.Le(W.own(v), W.cost(ys)))>

def not.con(+env: Fl.Val, +E: D.Env, +y: Cd.Val, +zs: Cd.Val, -G: Type, d: R.Is(D.Val.den(E, env), Cd.Val.con{y, zs}), h: R.True(Fl.Val.is_term(env))) -> G:
  K.ff(G, (%V.val.term(E, env, Cd.Val.con{y, zs}, d) : R.True(_); h))

def one.cost(+v: Cd.Val, +zs: Cd.Val, t: R.True(Ks.Val.is_term(v))) -> W.Le(W.own(v), W.cost(Cd.Val.con{v, zs})):
  W.le.to(W.own(v), Nat.add(W.one(v), W.cost(zs)), W.cost(Cd.Val.con{v, zs}),
    W.le.trans(W.own(v), W.one(v), Nat.add(W.one(v), W.cost(zs)), W.one.le(v, t), W.le.to(W.one(v), Nat.add(W.cost(zs), W.one(v)), Nat.add(W.one(v), W.cost(zs)), W.le.more(W.cost(zs), W.one(v)), W.add.comm(W.cost(zs), W.one(v)))),
    Equal.sym(Nat, W.cost(Cd.Val.con{v, zs}), Nat.add(W.one(v), W.cost(zs)), W.entry.add(v, W.own(v), W.cost(zs))))

def at.next(-E: D.Env, -a: Fl.Val, -b: Fl.Val, -j: Nat, +v: Cd.Val, +y: Cd.Val, +zs: Cd.Val, h: At(E, b, j, v, zs)) -> At(E, Fl.Val.con{a, b}, 1n+j, v, Cd.Val.con{y, zs}):
  (u, (e, (d, (t, l)))) = h
  (u, (e, (d, (t, W.le.trans(W.own(v), W.cost(zs), W.cost(Cd.Val.con{y, zs}), l, W.le.to(W.cost(zs), Nat.add(W.one(y), W.cost(zs)), W.cost(Cd.Val.con{y, zs}), W.le.more(W.one(y), W.cost(zs)),
    Equal.sym(Nat, W.cost(Cd.Val.con{y, zs}), Nat.add(W.one(y), W.cost(zs)), W.entry.add(y, W.own(y), W.cost(zs)))))))))

def env.at(ys: Cd.Val, env: Fl.Val, j: Nat, +E: D.Env, +v: Cd.Val, d: R.Is(D.Val.den(E, env), ys), +t: R.True(Ks.Val.are_terms(ys)), h: R.Is(D.Rho.at(D.Rho.of(ys), j), v)) -> At(E, env, j, v, ys):
  match ys:
    case Cd.Val.con{+y, +zs}:
      match env:
        case Fl.Val.con{+a, +b}:
          match j:
            case 0n:
              +e = {S.cons.at(D.Val.den(E, a), D.Val.den(E, b), y, zs, d) : R.P2(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs))}
              +i = {K.some.inj(Cd.Val, y, v, h) : {y == v : Cd.Val}}
              %i : At(E, Fl.Val.con{a, b}, 0n, _, Cd.Val.con{y, zs})
              (a, ({==}, (K.fst(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs), e), (K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), one.cost(y, zs, K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t))))))
            case 1n+i:
              at.next(E, a, b, i, v, y, zs, env.at(zs, b, i, E, v, K.snd(R.Is(D.Val.den(E, a), y), R.Is(D.Val.den(E, b), zs), S.cons.at(D.Val.den(E, a), D.Val.den(E, b), y, zs, d)), K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), h))
        case Fl.Val.nil{}:
          S.nil.con(At(E, Fl.Val.nil{}, j, v, Cd.Val.con{y, zs}), y, zs, d)
        case Fl.Val.odd{k}:
          K.no(At(E, Fl.Val.odd{k}, j, v, Cd.Val.con{y, zs}), Cd.Val.con{y, zs}, d)
        case Fl.Val.lab{+k}:
          not.con(Fl.Val.lab{k}, E, y, zs, At(E, Fl.Val.lab{k}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.rfl{}:
          not.con(Fl.Val.rfl{}, E, y, zs, At(E, Fl.Val.rfl{}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.opq{}:
          not.con(Fl.Val.opq{}, E, y, zs, At(E, Fl.Val.opq{}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.tup{+q, +a, +b}:
          not.con(Fl.Val.tup{q, a, b}, E, y, zs, At(E, Fl.Val.tup{q, a, b}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.ctor{+k, +vs}:
          not.con(Fl.Val.ctor{k, vs}, E, y, zs, At(E, Fl.Val.ctor{k, vs}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.nat{+n}:
          not.con(Fl.Val.nat{n}, E, y, zs, At(E, Fl.Val.nat{n}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.u32{+z}:
          not.con(Fl.Val.u32{z}, E, y, zs, At(E, Fl.Val.u32{z}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.word{+n, +w}:
          not.con(Fl.Val.word{n, w}, E, y, zs, At(E, Fl.Val.word{n, w}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.fun{+f, +vs}:
          not.con(Fl.Val.fun{f, vs}, E, y, zs, At(E, Fl.Val.fun{f, vs}, j, v, Cd.Val.con{y, zs}), d, {==})
        case Fl.Val.exp{+f, +vs}:
          not.con(Fl.Val.exp{f, vs}, E, y, zs, At(E, Fl.Val.exp{f, vs}, j, v, Cd.Val.con{y, zs}), d, {==})
    case Cd.Val.nil{}:
      K.no(At(E, env, j, v, Cd.Val.nil{}), v, h)
    case Cd.Val.lab{+k}:
      K.no(At(E, env, j, v, Cd.Val.lab{k}), v, h)
    case Cd.Val.rfl{}:
      K.no(At(E, env, j, v, Cd.Val.rfl{}), v, h)
    case Cd.Val.opq{}:
      K.no(At(E, env, j, v, Cd.Val.opq{}), v, h)
    case Cd.Val.tup{+q, +a, +b}:
      K.no(At(E, env, j, v, Cd.Val.tup{q, a, b}), v, h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.no(At(E, env, j, v, Cd.Val.fun{d, f, vs}), v, h)
    case Cd.Val.exp{+f, +vs}:
      K.no(At(E, env, j, v, Cd.Val.exp{f, vs}), v, h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.no(At(E, env, j, v, Cd.Val.pap{k, d, vs}), v, h)

# Numbers
# -------

# K held w words: a Nat whose value is one of them is not much larger
def double.add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.trans(Nat, 2n+Nat.double(m), 2n+Nat.add(m, m), 1n+Nat.add(m, 1n+m), Equal.cong(Nat, Nat, i => 2n+i, Nat.double(m), Nat.add(m, m), double.add(m)), Equal.cong(Nat, Nat, i => 1n+i, 1n+Nat.add(m, m), Nat.add(m, 1n+m), Equal.sym(Nat, Nat.add(m, 1n+m), 1n+Nat.add(m, m), W.add.succ(m, m))))

def double.four(+n: Nat) -> W.Le(Nat.double(n), Nat.mul(4n, n)):
  W.le.from(Nat.double(n), Nat.add(n, n), Nat.mul(4n, n), double.add(n), W.le.add(n, n, n, Nat.mul(3n, n), W.le.refl(n), W.le.to(n, Nat.add(Nat.mul(2n, n), n), Nat.add(n, Nat.mul(2n, n)), W.le.more(Nat.mul(2n, n), n), W.add.comm(Nat.mul(2n, n), n))))

def few.of(z: Nt.Number, -x: R.Cx, +i: Nat, +w: Nat, r: R.Ever(x, w), l: W.Le(W.own(D.K.num(z)), w)) -> R.Few(z, x, i):
  match z:
    case Nt.Number.nat{+n}:
      (w, (r, W.le.trans(Nat.double(n), w, Nat.add(w, Nat.double(i)), W.le.trans(Nat.double(n), Nat.mul(4n, n), w, double.four(n), W.le.trans(Nat.mul(4n, n), W.own(D.K.nat(n)), w, V.num.words(n), l)),
        W.le.to(w, Nat.add(Nat.double(i), w), Nat.add(w, Nat.double(i)), W.le.more(Nat.double(i), w), W.add.comm(Nat.double(i), w)))))
    case Nt.Number.u32{_}:
      Unit{}
    case Nt.Number.word{_, _}:
      Unit{}

# a value that is stored as a number is this number
def num.of(m: Maybe<&2, Nt.Number>, +u: Fl.Val, +E: D.Env, +t: Nt.Num, +v: Cd.Val, e: {Fl.Val.number(u) == m : Maybe<&2, Nt.Number>}, d: R.Is(D.Val.den(E, u), v), h: R.True(Nt.Number.has(m, t))) ->
  Sigma<&2, &2, Nt.Number, z => R.P3({v == D.K.num(z) : Cd.Val}, R.True(Nt.Num.is_eq(Nt.Num.of(z), t)), {u == Fl.Number.val(z) : Fl.Val})>:
  match m:
    case Some{+z}:
      +g = {V.val.is_number(u, z, e) : {u == Fl.Number.val(z) : Fl.Val}}
      (z, (K.some.inj(Cd.Val, v, D.K.num(z), Equal.trans(Maybe<&2, Cd.Val>, Some{v}, D.Val.den(E, u), Some{D.K.num(z)}, Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, u), Some{v}, d), (%Equal.sym(Fl.Val, u, Fl.Number.val(z), g) : R.Is(D.Val.den(E, _), D.K.num(z)); V.val.number(E, z)))), (h, g)))
    case None{}:
      K.ff(Sigma<&2, &2, Nt.Number, z => R.P3({v == D.K.num(z) : Cd.Val}, R.True(Nt.Num.is_eq(Nt.Num.of(z), t)), {u == Fl.Number.val(z) : Fl.Val})>, h)

def sort.num(-t: Nt.Num, -x: R.Cx, +i: Nat, -env: Fl.Val, -j: Nat, -u: Fl.Val, -v: Cd.Val, +w: Nat, r: R.Ever(x, w), l: W.Le(W.own(v), w), e: {Fl.Val.at(env, j) == Some{u} : Maybe<&2, Fl.Val>},
  g: Sigma<&2, &2, Nt.Number, z => R.P3({v == D.K.num(z) : Cd.Val}, R.True(Nt.Num.is_eq(Nt.Num.of(z), t)), {u == Fl.Number.val(z) : Fl.Val})>) -> R.Sorted(Dr.Sort.num{t}, Some{Fl.Atom.loc{j}}, x, i, env, v):
  (+z, (+a, (b, c))) = g
  (z, (a, (b, ((%c : {Fl.Val.at(env, j) == Some{_} : Maybe<&2, Fl.Val>}; e), few.of(z, x, i, w, r, (%a : W.Le(W.own(_), w); l))))))

# the sort of a value of the block
def sort.loc(so: Dr.Sort, +x: R.Cx, +i: Nat, -env: Fl.Val, +j: Nat, +u: Fl.Val, +v: Cd.Val, +w: Nat, r: R.Ever(x, w), l: W.Le(W.own(v), w), e: {Fl.Val.at(env, j) == Some{u} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(R.Cx.env(x), u), v), h: R.True(D.Sort.has(so, Some{u}))) ->
  R.Sorted(so, Some{Fl.Atom.loc{j}}, x, i, env, v):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      Equal.trans(Bool, Cd.Val.is_data(v), Fl.Val.is_data(u), True{}, Equal.sym(Bool, Fl.Val.is_data(u), Cd.Val.is_data(v), V.val.data(R.Cx.env(x), u, v, d)), h)
    case Dr.Sort.num{+t}:
      sort.num(t, x, i, env, j, u, v, w, r, l, e, num.of(Fl.Val.number(u), u, R.Cx.env(x), t, v, {==}, d, h))

# Clean values
# ------------

def Clean(-v: Cd.Val) -> Data:
  R.True(Ks.Val.is_clean(v))

def ent.clean(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> Clean(v):
  match e:
    case Dr.Ent{_, _, _, _}:
      (c, _) = h
      c

# a symbol that stands for no list stands for a value with no list inside
def sym.clean(s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val, +d: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v), c: R.True(Ks.Val.is_term(v))) -> Clean(v):
  match s:
    case Dr.Sym.nam{+i}:
      ent.clean(Dr.Tab.at(t, i), x, i, env, r, v, N.tab.at(t, x, env, r, h, i, v, d))
    case Dr.Sym.imm{+u}:
      V.val.clean(R.Cx.env(x), u, v, V.val.imm(R.Cx.env(x), u, v, d), c)
    case Dr.Sym.con{+a, +b}:
      {N.cons.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => R.True(Ks.Val.is_term(z)) -> Clean(z), v, d, y => z => i => j => k => K.ff(Clean(Cd.Val.con{y, z}), k)) : R.True(Ks.Val.is_term(v)) -> Clean(v)}(c)

def syms.clean(ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +xs: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs), +c: R.True(Ks.Val.are_terms(xs))) -> Clean(D.K.row(xs)):
  match ss:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, xs, d) : Clean(D.K.row(_))
      {==}
    case Con{+s, +rest}:
      {N.cons.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, rest), z => R.True(Ks.Val.are_terms(z)) -> Clean(D.K.row(z)), xs, d,
        y => z => i => j => +k => K.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(z)), sym.clean(s, t, x, env, r, h, y, i, K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(z), k)), syms.clean(rest, t, x, env, r, h, z, j, K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(z), k))))
        : R.True(Ks.Val.are_terms(xs)) -> Clean(D.K.row(xs))}(c)

def node.clean(nd: Dr.Node, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +v: Cd.Val, d: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v)) -> Clean(v):
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => Clean(z), v, d, y => z => i => j => +k => K.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(z),
        sym.clean(a, t, x, env, r, h, y, i, K.and.l(Ks.Val.is_term(y), Ks.Val.is_term(z), k)), sym.clean(b, t, x, env, r, h, z, j, K.and.r(Ks.Val.is_term(y), Ks.Val.is_term(z), k))))
    case Dr.Node.row{Con{+a, +as}}:
      S.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => Clean(z), v, d, zs => i => +k => syms.clean(Con{a, as}, t, x, env, r, h, zs, i, k))
    case Dr.Node.ctor{+k0, +as}:
      Vk.ctor.use(k0, D.Syms.den(R.Cx.defs(x), r, as), z => Clean(z), v, d, zs => i => +k => syms.clean(as, t, x, env, r, h, zs, i, k))
    case Dr.Node.fun{e, f, +vs}:
      S.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{e, f, z}, z => Clean(z), v, d, zs => i => {==})
    case Dr.Node.pap{k, e, +a}:
      S.map.use(D.Sym.den(R.Cx.defs(x), r, a), z => Cd.Val.pap{k, e, z}, z => Clean(z), v, d, zs => i => {==})
    case Dr.Node.exp{f, +vs}:
      S.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => Clean(z), v, d, zs => i => {==})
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

def num.eq(a: Nt.Num, b: Nt.Num, h: R.True(Nt.Num.is_eq(a, b))) -> {a == b : Nt.Num}:
  match a b:
    case Nt.Num.nat{} Nt.Num.nat{}:
      {==}
    case Nt.Num.u32{} Nt.Num.u32{}:
      {==}
    case Nt.Num.word{+m} Nt.Num.word{+n}:
      Equal.cong(Nat, Nt.Num, i => Nt.Num.word{i}, m, n, P.nat.eq(m, n, h))
    case Nt.Num.nat{} Nt.Num.u32{}:
      K.ff({Nt.Num.nat{} == Nt.Num.u32{} : Nt.Num}, h)
    case Nt.Num.nat{} Nt.Num.word{n}:
      K.ff({Nt.Num.nat{} == Nt.Num.word{n} : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.nat{}:
      K.ff({Nt.Num.u32{} == Nt.Num.nat{} : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.word{n}:
      K.ff({Nt.Num.u32{} == Nt.Num.word{n} : Nt.Num}, h)
    case Nt.Num.word{m} Nt.Num.nat{}:
      K.ff({Nt.Num.word{m} == Nt.Num.nat{} : Nt.Num}, h)
    case Nt.Num.word{m} Nt.Num.u32{}:
      K.ff({Nt.Num.word{m} == Nt.Num.u32{} : Nt.Num}, h)

def sort.eq(a: Dr.Sort, b: Dr.Sort, h: R.True(Dr.Sort.is_eq(a, b))) -> {a == b : Dr.Sort}:
  match a b:
    case Dr.Sort.any{} Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{} Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{} Dr.Sort.data{}:
      {==}
    case Dr.Sort.num{+t} Dr.Sort.num{+u}:
      Equal.cong(Nt.Num, Dr.Sort, i => Dr.Sort.num{i}, t, u, num.eq(t, u, h))
    case Dr.Sort.any{} Dr.Sort.free{}:
      K.ff({Dr.Sort.any{} == Dr.Sort.free{} : Dr.Sort}, h)
    case Dr.Sort.any{} Dr.Sort.data{}:
      K.ff({Dr.Sort.any{} == Dr.Sort.data{} : Dr.Sort}, h)
    case Dr.Sort.any{} Dr.Sort.num{u}:
      K.ff({Dr.Sort.any{} == Dr.Sort.num{u} : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.any{}:
      K.ff({Dr.Sort.free{} == Dr.Sort.any{} : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.data{}:
      K.ff({Dr.Sort.free{} == Dr.Sort.data{} : Dr.Sort}, h)
    case Dr.Sort.free{} Dr.Sort.num{u}:
      K.ff({Dr.Sort.free{} == Dr.Sort.num{u} : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.any{}:
      K.ff({Dr.Sort.data{} == Dr.Sort.any{} : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.free{}:
      K.ff({Dr.Sort.data{} == Dr.Sort.free{} : Dr.Sort}, h)
    case Dr.Sort.data{} Dr.Sort.num{u}:
      K.ff({Dr.Sort.data{} == Dr.Sort.num{u} : Dr.Sort}, h)
    case Dr.Sort.num{t} Dr.Sort.any{}:
      K.ff({Dr.Sort.num{t} == Dr.Sort.any{} : Dr.Sort}, h)
    case Dr.Sort.num{t} Dr.Sort.free{}:
      K.ff({Dr.Sort.num{t} == Dr.Sort.free{} : Dr.Sort}, h)
    case Dr.Sort.num{t} Dr.Sort.data{}:
      K.ff({Dr.Sort.num{t} == Dr.Sort.data{} : Dr.Sort}, h)

# the sort of a constructor does not look at how many values the code has bound
def look.any(s: Dr.Sym, -es: Tr.Tree<Maybe<&2, Dr.Ent>>, -m: Nat, -n: Nat, -n2: Nat) -> {Dr.Tab.look(Dr.Tab{es, m, n}, s) == Dr.Tab.look(Dr.Tab{es, m, n2}, s) : Dr.Look}:
  match s:
    case Dr.Sym.nam{_}:
      {==}
    case Dr.Sym.imm{_}:
      {==}
    case Dr.Sym.con{_, _}:
      {==}

def sort.any(s: Nt.Special, as: List<&2, Dr.Sym>, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +n2: Nat) -> {Dr.Ctor.sort(s, as, Dr.Tab{es, m, n}) == Dr.Ctor.sort(s, as, Dr.Tab{es, m, n2}) : Dr.Sort}:
  match s as:
    case Nt.Special.succ{} Con{+p, Nil{}}:
      Equal.cong(Dr.Look, Dr.Sort, l => Dr.Ctor.sort.succ(l), Dr.Tab.look(Dr.Tab{es, m, n}, p), Dr.Tab.look(Dr.Tab{es, m, n2}, p), look.any(p, es, m, n, n2))
    case Nt.Special.u32{} Con{+p, Nil{}}:
      Equal.cong(Dr.Look, Dr.Sort, l => Dr.Ctor.sort.u32(Dr.Look.sort(l)), Dr.Tab.look(Dr.Tab{es, m, n}, p), Dr.Tab.look(Dr.Tab{es, m, n2}, p), look.any(p, es, m, n, n2))
    case Nt.Special.wcon{} Con{+b, Con{+p, Nil{}}}:
      %look.any(b, es, m, n, n2) : {Dr.Ctor.sort.word(Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b)), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p))) == Dr.Ctor.sort.word(Dr.Look.is_bool(_), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n2}, p))) : Dr.Sort}
      %look.any(p, es, m, n, n2) : {Dr.Ctor.sort.word(Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b)), Dr.Look.sort(Dr.Tab.look(Dr.Tab{es, m, n}, p))) == Dr.Ctor.sort.word(Dr.Look.is_bool(Dr.Tab.look(Dr.Tab{es, m, n}, b)), Dr.Look.sort(_)) : Dr.Sort}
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

def kind.ctor(+k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +so: Dr.Sort, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +n2: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(Dr.Tab{es, m, n2}, x, env, r), -v: Cd.Val, e: R.True(Dr.Sort.is_eq(so, Dr.Node.sort(Dr.Node.ctor{k, as}, so, Dr.Tab{es, m, n}))),
  d: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.ctor{k, as}), v)) -> Sorts(so, x, D.Rho.length(r), env, v):
  %Equal.sym(Dr.Sort, so, Dr.Ctor.sort(Nt.Special.of(k), as, Dr.Tab{es, m, n2}),
      Equal.trans(Dr.Sort, so, Dr.Node.sort(Dr.Node.ctor{k, as}, so, Dr.Tab{es, m, n}), Dr.Ctor.sort(Nt.Special.of(k), as, Dr.Tab{es, m, n2}), sort.eq(so, Dr.Node.sort(Dr.Node.ctor{k, as}, so, Dr.Tab{es, m, n}), e),
        Equal.trans(Dr.Sort, Dr.Node.sort(Dr.Node.ctor{k, as}, so, Dr.Tab{es, m, n}), Dr.Ctor.sort(Nt.Special.of(k), as, Dr.Tab{es, m, n}), Dr.Ctor.sort(Nt.Special.of(k), as, Dr.Tab{es, m, n2}), P.ctor.sort(k, as, so, Dr.Tab{es, m, n}), sort.any(Nt.Special.of(k), as, es, m, n, n2))))
    : Sorts(_, x, D.Rho.length(r), env, v)
  Vk.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, as), z => Sorts(Dr.Ctor.sort(Nt.Special.of(k), as, Dr.Tab{es, m, n2}), x, D.Rho.length(r), env, z), v, d,
    zs => i => t => Ns.ctor.claim(Nt.Special.of(k), as, Dr.Tab{es, m, n2}, x, env, r, h, k, Vp.special.named(k), zs, i))

def kind.of(nd: Dr.Node, so: Dr.Sort, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +n2: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(Dr.Tab{es, m, n2}, x, env, r), -v: Cd.Val, e: R.True(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, m, n}))), d: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v)) ->
  Sorts(so, x, D.Rho.length(r), env, v):
  match nd so:
    case Dr.Node.ctor{+k, +as} +so0:
      kind.ctor(k, as, so0, es, m, n, n2, x, env, r, h, v, e, d)
    case Dr.Node.tup{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.tup{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.tup{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.tup{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.row{_} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.row{_} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.row{_} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.row{_} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.fun{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.fun{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.fun{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.fun{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.pap{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.pap{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.pap{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.pap{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.exp{_, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.exp{_, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.exp{_, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.exp{_, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.any{} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.any{} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.any{} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.any{} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.norm{_} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.norm{_} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.norm{_} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.norm{_} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.view{_, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.view{_, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.view{_, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.view{_, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.two{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.two{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.two{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.two{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.part{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.part{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.part{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.part{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.rest{_, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.rest{_, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.rest{_, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.rest{_, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.tail{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.tail{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.tail{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.tail{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.open{_} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.open{_} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.open{_} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.open{_} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.prim{_, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.prim{_, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.prim{_, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.prim{_, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.any{}:
      Unit{}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.free{}:
      Unit{}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.data{}:
      K.ff(Sorts(Dr.Sort.data{}, x, D.Rho.length(r), env, v), e)
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.num{t}:
      K.ff(Sorts(Dr.Sort.num{t}, x, D.Rho.length(r), env, v), e)

# Entries
# -------

def none.ent(nd: Dr.Node, +so: Dr.Sort, +x: R.Cx, -i: Nat, -env: Fl.Val, +r: D.Rho(), +r2: D.Rho(), +l: L.Less(r, r2), +v: Cd.Val, h: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), c: Clean(v), k: Sorts(so, x, i, env, v)) -> R.EntOk(Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2, v):
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, Dr.Node.tup{q, a, b}, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.row{Con{+a, +as}}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, Dr.Node.row{Con{a, as}}, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.ctor{+k0, +as}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, Dr.Node.ctor{k0, as}, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.fun{+q, +f, +vs}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, Dr.Node.fun{q, f, vs}, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.pap{+k0, +q, +a}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, Dr.Node.pap{k0, q, a}, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.exp{+f, +vs}:
      (c, (Unit{}, (L.node(R.Cx.defs(x), r, r2, l, Dr.Node.exp{f, vs}, v, h), (k, (Unit{}, Unit{})))))
    case Dr.Node.any{}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.any{}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.row{Nil{}}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.row{Nil{}}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.norm{a1}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.norm{a1}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.view{a1, a2}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.view{a1, a2}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.two{a1, a2, a3}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.two{a1, a2, a3}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.part{a1, a2, a3}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.part{a1, a2, a3}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.rest{a1, a2}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.rest{a1, a2}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.tail{a1, a2, a3}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.tail{a1, a2, a3}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.open{a1}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.open{a1}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.prim{a1, a2, a3}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.prim{a1, a2, a3}, so, None{}}, x, i, env, r2, v), v, h)
    case Dr.Node.pick{a1, a2, a3, a4, a5}:
      K.no(R.EntOk(Dr.Ent{None{}, Dr.Node.pick{a1, a2, a3, a4, a5}, so, None{}}, x, i, env, r2, v), v, h)

def loc.ent(+j: Nat, +so: Dr.Sort, +x: R.Cx, +i: Nat, +env: Fl.Val, -r: D.Rho(), +v: Cd.Val, +ys: Cd.Val, +w: Nat, m: R.Ever(x, w), l: W.Le(W.cost(ys), w), h: At(R.Cx.env(x), env, j, v, ys), f: R.True(D.Sort.has(so, Fl.Val.at(env, j)))) ->
  R.EntOk(Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, so, None{}}, x, i, env, r, v):
  (+u, (+e, (+d, (t, n)))) = h
  (V.val.clean(R.Cx.env(x), u, v, d, t), ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, j), Some{u}, e) : R.Is(D.Vals.den(_, R.Cx.env(x)), v); d), (Unit{},
    (sort.loc(so, x, i, env, j, u, v, w, m, W.le.trans(W.own(v), W.cost(ys), w, n, l), e, d, (%e : R.True(D.Sort.has(so, _)); f)), (Unit{}, Unit{})))))

# the last name stands for a
def last.any(+r: D.Rho(), +a: Maybe<&2, Cd.Val>, -i: Nat, e: {i == D.Rho.length(r) : Nat}) -> {D.Rho.at(D.Rho.snoc(r, a), i) == a : Maybe<&2, Cd.Val>}:
  %Equal.sym(Nat, i, D.Rho.length(r), e) : {D.Rho.at(D.Rho.snoc(r, a), _) == a : Maybe<&2, Cd.Val>}
  N.rho.last(r, a)

def loc.name(a: Maybe<&2, Cd.Val>, +j: Nat, +so: Dr.Sort, +x: R.Cx, +i: Nat, +env: Fl.Val, -r: D.Rho(), +ys: Cd.Val, +w: Nat, m: R.Ever(x, w), l: W.Le(W.cost(ys), w), d: R.Is(D.Val.den(R.Cx.env(x), env), ys), t: R.True(Ks.Val.are_terms(ys)), e: {D.Rho.at(D.Rho.of(ys), j) == a : Maybe<&2, Cd.Val>},
  f: R.True(D.Sort.has(so, Fl.Val.at(env, j)))) -> R.NameOk(a, Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, so, None{}}, x, i, env, r):
  match a:
    case Some{+v}:
      loc.ent(j, so, x, i, env, r, v, ys, w, m, l, env.at(ys, env, j, R.Cx.env(x), v, d, t, e), f)
    case None{}:
      Unit{}

def none.name(a: Maybe<&2, Cd.Val>, +nd: Dr.Node, +so: Dr.Sort, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +p: Nat, +n: Nat, +x: R.Cx, +i: Nat, +env: Fl.Val, +r: D.Rho(), +r2: D.Rho(), +l: L.Less(r, r2), +h: R.TabOk(Dr.Tab{es, p, Fl.Val.length(env)}, x, env, r), +e: {D.Node.den(R.Cx.defs(x), r, nd) == a : Maybe<&2, Cd.Val>},
  s: R.True(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, p, n}))), ei: {i == D.Rho.length(r) : Nat}) -> R.NameOk(a, Dr.Ent{None{}, nd, so, None{}}, x, i, env, r2):
  match a:
    case Some{+v}:
      none.ent(nd, so, x, i, env, r, r2, l, v, e, node.clean(nd, Dr.Tab{es, p, Fl.Val.length(env)}, x, env, r, h, v, e),
        (%Equal.sym(Nat, i, D.Rho.length(r), ei) : Sorts(so, x, _, env, v); kind.of(nd, so, es, p, n, Fl.Val.length(env), x, env, r, h, v, s, e)))
    case None{}:
      Unit{}

# Tables
# ------

# how many names there are
def names.length(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, -n: Nat, +kd: List<&2, Cd.Def>, +gs: D.Rho(), -h: R.True(D.Ents.are_right(es, m, n))) -> {m == D.Rho.length(D.Ents.eval(kd, D.Ix.list(es, m), gs)) : Nat}:
  Equal.trans(Nat, m, List.length(&2, Dr.Ent, D.Ix.list(es, m)), D.Rho.length(D.Ents.eval(kd, D.Ix.list(es, m), gs)), Tv.list.length(es, m),
    Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, D.Ix.list(es, m), gs)), List.length(&2, Dr.Ent, D.Ix.list(es, m)), P.eval.length(D.Ix.list(es, m), kd, gs)))

def loc.ents(+j: Nat, +so: Dr.Sort, +ix: Tr.Tree<Maybe<&2, Dr.Ent>>, +p: Nat, +x: R.Cx, +env: Fl.Val, +ys: Cd.Val, +w: Nat, g: R.Ever(x, w), l: W.Le(W.cost(ys), w), d: R.Is(D.Val.den(R.Cx.env(x), env), ys), t: R.True(Ks.Val.are_terms(ys)), h: R.True(D.Ents.are_right(ix, p, j)),
  f: R.True(D.Sort.has(so, Fl.Val.at(env, j))), k: R.EntsOk(D.Ix.list(ix, p), x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys)))) ->
  R.EntsOk(Con{Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, so, None{}}, D.Ix.list(ix, p)}, x, env, D.Rho.snoc(D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys)), D.Rho.at(D.Rho.of(ys), j))):
  +r = D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys))
  +a = D.Rho.at(D.Rho.of(ys), j)
  +e = {Equal.sym(Nat, D.Rho.length(D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys))), List.length(&2, Dr.Ent, D.Ix.list(ix, p)), P.eval.length(D.Ix.list(ix, p), R.Cx.defs(x), D.Rho.of(ys))) : {List.length(&2, Dr.Ent, D.Ix.list(ix, p)) == D.Rho.length(D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys))) : Nat}}
  ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(D.Rho.snoc(r, a), List.length(&2, Dr.Ent, D.Ix.list(ix, p))), a, last.any(r, a, List.length(&2, Dr.Ent, D.Ix.list(ix, p)), e)) : R.NameOk(_, Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, so, None{}}, x, List.length(&2, Dr.Ent, D.Ix.list(ix, p)), env, D.Rho.snoc(r, a));
      loc.name(a, j, so, x, List.length(&2, Dr.Ent, D.Ix.list(ix, p)), env, D.Rho.snoc(r, a), ys, w, g, l, d, t, {==}, f)),
    N.ents.more(D.Ix.list(ix, p), x, env, r, a, W.le.eq(List.length(&2, Dr.Ent, D.Ix.list(ix, p)), D.Rho.length(r), e), k))

def none.ents(+nd: Dr.Node, +so: Dr.Sort, +ix: Tr.Tree<Maybe<&2, Dr.Ent>>, +p: Nat, +n: Nat, +x: R.Cx, +env: Fl.Val, +ys: Cd.Val, s: R.True(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{ix, p, n}))), +h: R.True(D.Ents.are_right(ix, p, n)),
  +k: R.EntsOk(D.Ix.list(ix, p), x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys)))) ->
  R.EntsOk(Con{Dr.Ent{None{}, nd, so, None{}}, D.Ix.list(ix, p)}, x, env, D.Rho.snoc(D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys)), D.Node.den(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys)), nd))):
  +r = D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys))
  +a = D.Node.den(R.Cx.defs(x), D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys)), nd)
  +e = {Equal.sym(Nat, D.Rho.length(D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys))), List.length(&2, Dr.Ent, D.Ix.list(ix, p)), P.eval.length(D.Ix.list(ix, p), R.Cx.defs(x), D.Rho.of(ys))) : {List.length(&2, Dr.Ent, D.Ix.list(ix, p)) == D.Rho.length(D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, p), D.Rho.of(ys))) : Nat}}
  ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(D.Rho.snoc(r, a), List.length(&2, Dr.Ent, D.Ix.list(ix, p))), a, last.any(r, a, List.length(&2, Dr.Ent, D.Ix.list(ix, p)), e)) : R.NameOk(_, Dr.Ent{None{}, nd, so, None{}}, x, List.length(&2, Dr.Ent, D.Ix.list(ix, p)), env, D.Rho.snoc(r, a));
      none.name(a, nd, so, ix, p, n, x, List.length(&2, Dr.Ent, D.Ix.list(ix, p)), env, r, D.Rho.snoc(r, a), N.less.snoc(r, a),
        (Fi.right.length(ix, p, n, h), (names.length(ix, p, n, R.Cx.defs(x), D.Rho.of(ys), h), ({==}, k))), {==}, s, e)),
    N.ents.more(D.Ix.list(ix, p), x, env, r, a, W.le.eq(List.length(&2, Dr.Ent, D.Ix.list(ix, p)), D.Rho.length(r), e), k))

def ents.right(+ix: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat, +n: Nat, +x: R.Cx, +env: Fl.Val, +ys: Cd.Val, +w: Nat, +g: R.Ever(x, w), +l: W.Le(W.cost(ys), w), +d: R.Is(D.Val.den(R.Cx.env(x), env), ys), +t: R.True(Ks.Val.are_terms(ys)), h: R.True(D.Ents.are_right(ix, m, n)),
  f: R.True(D.Ents.fit(D.Ix.list(ix, m), env))) -> R.EntsOk(D.Ix.list(ix, m), x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, m), D.Rho.of(ys))):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      {Fi.right.use(Tn.Tree.nat.get(~Dr.Ent, ix, p), ix, p, n, e0 => n0 => R.True(D.Ents.fit(Con{Tv.Entry(e0), D.Ix.list(ix, p)}, env)) -> R.EntsOk(Con{Tv.Entry(e0), D.Ix.list(ix, p)}, x, env, D.Ents.eval(R.Cx.defs(x), Con{Tv.Entry(e0), D.Ix.list(ix, p)}, D.Rho.of(ys))), h,
        j => so => k => +f0 => loc.ents(j, so, ix, p, x, env, ys, w, g, l, d, t, k, K.and.l(D.Sort.has(so, Fl.Val.at(env, j)), D.Ents.fit(D.Ix.list(ix, p), env), f0), ents.right(ix, p, j, x, env, ys, w, g, l, d, t, k, K.and.r(D.Sort.has(so, Fl.Val.at(env, j)), D.Ents.fit(D.Ix.list(ix, p), env), f0))),
        nd => so => s => k => f0 => none.ents(nd, so, ix, p, n, x, env, ys, s, k, ents.right(ix, p, n, x, env, ys, w, g, l, d, t, k, f0)))
        : R.True(D.Ents.fit(D.Ix.list(ix, 1n+p), env)) -> R.EntsOk(D.Ix.list(ix, 1n+p), x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(ix, 1n+p), D.Rho.of(ys)))}(f)

# the table of a template, where its block starts with the values env, which are ys in K. w:
# what K held
def tab.right(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +x: R.Cx, +env: Fl.Val, +ys: Cd.Val, +w: Nat, g: R.Ever(x, w), l: W.Le(W.cost(ys), w), d: R.Is(D.Val.den(R.Cx.env(x), env), ys), t: R.True(Ks.Val.are_terms(ys)), +h: R.True(D.Ents.are_right(es, m, n)),
  f: R.True(D.Ents.fit(D.Ix.list(es, m), env)), e: {n == Fl.Val.length(env) : Nat}) -> R.TabOk(Dr.Tab{es, m, n}, x, env, D.Ents.eval(R.Cx.defs(x), D.Ix.list(es, m), D.Rho.of(ys))):
  (Tv.list.length(es, m), (names.length(es, m, n, R.Cx.defs(x), D.Rho.of(ys), h), (e, ents.right(es, m, n, x, env, ys, w, g, l, d, t, h, f))))
