# Drive, codes: Data
# ==================
#
# Whether a value is Data, as the optimizer sees it (Dr.Tab.data): it looks into what it
# knows, up to a name whose value only the program has.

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
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./code_sym.bend as Sy
# the laws of other packages that the proofs use are filled in these files
import ./tab_names.bend as Tn
import ./val_imm.bend as Vi
import ./val_den.bend as Vd
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/kit.bend as K

# Lists
# -----

# all values of the list xs are Data
def all_data(xs: Cd.Val) -> Bool:
  match xs:
    case Cd.Val.con{a, b}:
      Bool.and(Cd.Val.is_data(a), all_data(b))
    case _:
      True{}

def append.data(xs: Cd.Val, +ys: Cd.Val) -> {all_data(Cd.Val.append(xs, ys)) == Bool.and(all_data(xs), all_data(ys)) : Bool}:
  match xs:
    case Cd.Val.con{+a, +b}:
      +t1 = Cd.Val.is_data(a)
      -t2 = Bool.and(t1, all_data(Cd.Val.append(b, ys)))
      %Equal.sym(Bool, Bool.and(Bool.and(t1, all_data(b)), all_data(ys)), Bool.and(t1, Bool.and(all_data(b), all_data(ys))), K.assoc(t1, all_data(b), all_data(ys))) : {t2 == _ : Bool}
      %append.data(b, ys) : {t2 == Bool.and(t1, _) : Bool}
      {==}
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

def one.data(+v: Cd.Val) -> {all_data(Sy.one(v)) == Cd.Val.is_data(v) : Bool}:
  K.and.t(Cd.Val.is_data(v))

# the pairs of the values xs
def row.data(xs: Cd.Val) -> {Cd.Val.is_data(D.K.row(xs)) == all_data(xs) : Bool}:
  match xs:
    case Cd.Val.con{+a, +b}:
      Equal.cong(Bool, Bool, z => Bool.and(Cd.Val.is_data(a), z), Cd.Val.is_data(D.K.row(b)), all_data(b), row.data(b))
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

def con.data(dead: Bool, +a: Cd.Val, m: Maybe<&2, Cd.Val>, -b: Bool, -xs: Cd.Val, h: R.Is(Cd.Val.fields.con(dead, a, m), xs), f: @+ys: Cd.Val -> @+e: R.Is(m, ys) -> {b == all_data(ys) : Bool}) ->
  {Bool.and(Bool.or(dead, Cd.Val.is_data(a)), b) == all_data(xs) : Bool}:
  match dead m:
    case False{} Some{+ys}:
      Sy.is.use(Cd.Val.con{a, ys}, z => {Bool.and(Cd.Val.is_data(a), b) == all_data(z) : Bool}, xs, h, Equal.cong(Bool, Bool, z => Bool.and(Cd.Val.is_data(a), z), b, all_data(ys), f(ys, {==})))
    case False{} None{}:
      Sy.no.use({Bool.and(Cd.Val.is_data(a), b) == all_data(xs) : Bool}, xs, h)
    case True{} _:
      Sy.no.use({b == all_data(xs) : Bool}, xs, h)

def fields.data(n: Nat, t: Cd.Val, +xs: Cd.Val, h: R.Is(Cd.Val.fields(n, t), xs)) -> {Cd.Val.is_data(t) == all_data(xs) : Bool}:
  match n t:
    case 0n Cd.Val.lab{+k}:
      By.bool(Cd.Val.is_unit(t), ok => @h2: R.Is(Cd.Val.fields.end(ok), xs) -> {Cd.Val.is_data(Cd.Val.lab{k}) == all_data(xs) : Bool}, h2 => Sy.is.use(Cd.Val.nil{}, z => {True{} == all_data(z) : Bool}, xs, h2, {==}), h2 => Sy.no.use({True{} == all_data(xs) : Bool}, xs, h2))(h)
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      con.data(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b), Cd.Val.is_data(b), xs, h, ys => e => fields.data(p, b, ys, e))
    case _ Cd.Val.rfl{}:
      Sy.no.use({True{} == all_data(xs) : Bool}, xs, h)
    case _ Cd.Val.opq{}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.tup{+q, +a, +b}:
      Sy.no.use({Cd.Val.is_data(t) == all_data(xs) : Bool}, xs, h)
    case _ Cd.Val.fun{_, _, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case _ Cd.Val.exp{_, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case _ Cd.Val.pap{_, _, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case _ Cd.Val.nil{}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case _ Cd.Val.con{_, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.lab{_}:
      Sy.no.use({True{} == all_data(xs) : Bool}, xs, h)
# What the optimizer sees
# -----------------------

# what it says of a value that is Data or not (b)
def Dig.is(d: Dr.Dig, -kd: List<&2, Cd.Def>, -r: D.Rho(), -b: Bool) -> Data:
  match d:
    case Dr.Dig.more{ss}:
      Sigma<&2, &2, Cd.Val, ys => K.P2(R.Is(D.Syms.den(kd, r, ss), ys), {b == all_data(ys) : Bool})>
    case Dr.Dig.no{}:
      K.No(b)
    case Dr.Dig.ask{i}:
      Sigma<&2, &2, Cd.Val, w => K.P2(R.Is(D.Rho.at(r, i), w), {b == Cd.Val.is_data(w) : Bool})>

def row.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Row.den(m), x), f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> G(D.K.row(ys))) -> G(x):
  match m:
    case Some{+ys}:
      Vk.when.use(Ks.Val.are_terms(ys), u => Some{D.K.row(ys)}, G(x), x, h, t => e => Sy.is.use(D.K.row(ys), G, x, e, f(ys, {==})))
    case None{}:
      Sy.no.use(G(x), x, h)

# a value whose sort says that it is Data
def sort.data(-kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, h: K.Yes(Cd.Val.is_data(v))) -> Dig.is(Dr.Dig.more{Nil{}}, kd, r, Cd.Val.is_data(v)):
  (Cd.Val.nil{}, ({==}, h))

def sort.num(-t: Nt.Num, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, h: R.Sorted(Dr.Sort.num{t}, at, x, i, env, v)) -> Dig.is(Dr.Dig.more{Nil{}}, kd, r, Cd.Val.is_data(v)):
  (+z, p) = h
  (e, _) = p
  sort.data(kd, r, v, (%Equal.sym(Cd.Val, v, D.K.num(z), e) : K.Yes(Cd.Val.is_data(_)); V.num.data(z)))

# a value of which only its node is known
def node.dig(nd: Dr.Node, +i: Nat, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, k: R.Is(D.Rho.at(r, i), v), h: R.Known(nd, R.Cx.env(x), env, r, v)) ->
  Dig.is(Dr.Ent.dig(i, Dr.Ent{None{}, nd, Dr.Sort.any{}, None{}}), R.Cx.defs(x), r, Cd.Val.is_data(v)):
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => Dig.is(Dr.Dig.pair(Cd.Quan.is_dead(q), a, b), R.Cx.defs(x), r, Cd.Val.is_data(z)), v, h,
        y => z => p => q2 => t => (-t1 = Cd.Val.is_data(z); By.bool(Cd.Quan.is_dead(q), dead => Dig.is(Dr.Dig.pair(dead, a, b), R.Cx.defs(x), r, Bool.and(Bool.or(dead, Cd.Val.is_data(y)), t1)), (Sy.one(z), (Sy.syms.one(b, R.Cx.defs(x), r, z, q2), Equal.sym(Bool, all_data(Sy.one(z)), t1, one.data(z)))), (Sy.two(y, z), (Sy.syms.two(a, b, R.Cx.defs(x), r, y, z, p, q2), Equal.cong(Bool, Bool, u => Bool.and(Cd.Val.is_data(y), u), t1, all_data(Sy.one(z)), Equal.sym(Bool, all_data(Sy.one(z)), t1, one.data(z))))))))
    case Dr.Node.row{Con{+a, +as}}:
      row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => Dig.is(Dr.Dig.more{Con{a, as}}, R.Cx.defs(x), r, Cd.Val.is_data(z)), v, h, ys => p => (ys, (p, row.data(ys))))
    case Dr.Node.row{Nil{}}:
      Sy.no.use(Dig.is(Dr.Dig.more{Nil{}}, R.Cx.defs(x), r, Cd.Val.is_data(v)), v, h)
    case Dr.Node.ctor{+k, +as}:
      Vk.ctor.use(k, R.den.defs(x, r, as), z => Dig.is(Dr.Dig.more{as}, R.Cx.defs(x), r, Cd.Val.is_data(z)), v, h, ys => p => t => (ys, (p, row.data(ys))))
    case Dr.Node.tail{_, _, Con{_, +as}}:
      (_, q) = h
      (+xs, q2) = q
      (p, f) = q2
      (xs, (p, fields.data(1n+List.length(&2, Dr.Sym, as), v, xs, f)))
    case Dr.Node.tail{_, _, Nil{}}:
      Empty.absurd(Dig.is(Dr.Dig.more{Nil{}}, R.Cx.defs(x), r, Cd.Val.is_data(v)), h)
    case Dr.Node.fun{+d, +f, +vs}:
      Vk.map.use(R.den.defs(x, r, vs), z => Cd.Val.fun{d, f, z}, z => K.No(Cd.Val.is_data(z)), v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +p}:
      Vk.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{j, d, z}, z => K.No(Cd.Val.is_data(z)), v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(R.den.defs(x, r, vs), z => Cd.Val.exp{f, z}, z => K.No(Cd.Val.is_data(z)), v, h, ys => p => {==})
    case Dr.Node.any{}:
      (v, (k, {==}))
    case Dr.Node.norm{_}:
      (v, (k, {==}))
    case Dr.Node.view{_, _}:
      (v, (k, {==}))
    case Dr.Node.two{_, _, _}:
      (v, (k, {==}))
    case Dr.Node.part{_, _, _}:
      (v, (k, {==}))
    case Dr.Node.rest{_, _}:
      (v, (k, {==}))
    case Dr.Node.open{_}:
      (v, (k, {==}))
    case Dr.Node.prim{_, _, _}:
      (v, (k, {==}))
    case Dr.Node.pick{_, _, _, _, _}:
      (v, (k, {==}))

def ent.dig(e: Dr.Ent, +i: Nat, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, w0: R.Is(D.Rho.at(r, i), v), h: R.EntOk(e, x, i, env, r, v)) -> Dig.is(Dr.Ent.dig(i, e), R.Cx.defs(x), r, Cd.Val.is_data(v)):
  match e:
    case Dr.Ent{_, Dr.Node.any{}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.any{}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.any{}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.any{}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.any{}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.tup{_, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.tup{_, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.tup{+q, +a, +b}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tup{q, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.tup{+q, +a, +b}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tup{q, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.row{_}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.row{_}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.row{+as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.row{as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.row{+as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.row{as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.ctor{_, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.ctor{_, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.ctor{+k, +as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.ctor{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.ctor{+k, +as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.ctor{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.norm{_}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.norm{_}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.norm{+a}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.norm{a}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.norm{+a}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.norm{a}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.view{_, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.view{+k, +as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.view{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.view{+k, +as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.view{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.two{_, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.two{_, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.two{+l, +a, +b}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.two{l, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.two{+l, +a, +b}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.two{l, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.fun{_, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.fun{_, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.fun{+d, +f, +vs}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.fun{d, f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.fun{+d, +f, +vs}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.fun{d, f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.pap{_, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.pap{_, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.pap{+k, +d, +p}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pap{k, d, p}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.pap{+k, +d, +p}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pap{k, d, p}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.exp{_, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.exp{_, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.exp{+f, +vs}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.exp{f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.exp{+f, +vs}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.exp{f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.part{+s, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.part{+s, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.part{+s, +f, +j}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.part{s, f, j}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.part{+s, +f, +j}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.part{s, f, j}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.rest{+s, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.rest{+s, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.rest{+s, +n}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.rest{s, n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.rest{+s, +n}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.rest{s, n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.tail{+s, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.tail{+s, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.tail{+s, +n, +as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tail{s, n, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.tail{+s, +n, +as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tail{s, n, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.open{_}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.open{_}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.open{+n}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.open{n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.open{+n}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.open{n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.prim{_, _, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.prim{_, _, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.prim{+p, +a, +b}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.prim{p, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.prim{+p, +a, +b}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.prim{p, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.pick{_, _, _, +s, _}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.pick{_, _, _, +s, _}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{_, Dr.Node.pick{+o, +a, +b, +s, +t}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pick{o, a, b, s, t}, i, x, env, r, v, w0, n0)
    case Dr.Ent{_, Dr.Node.pick{+o, +a, +b, +s, +t}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pick{o, a, b, s, t}, i, x, env, r, v, w0, n0)

# Whether some values are Data
# ----------------------------

# what d says when all values are Data or not (b)
def Dat.is(d: Dr.Dat, -r: D.Rho(), -b: Bool) -> Data:
  match d:
    case Dr.Dat.yes{}:
      K.Yes(b)
    case Dr.Dat.no{}:
      K.No(b)
    # a value that must be Data when they all are
    case Dr.Dat.ask{i}:
      Sigma<&2, &2, Cd.Val, w => K.P2(R.Is(D.Rho.at(r, i), w), K.No(Bool.and(b, Bool.not(Cd.Val.is_data(w)))))>
    case Dr.Dat.far{}:
      Unit

def dat.all(n: Nat, ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +xs: Cd.Val, h: R.is.defs2(x, r, ss, xs)) -> Dat.is(Dr.Tab.data(n, t, ss), r, all_data(xs)):
  match n ss:
    case _ Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => K.Yes(all_data(z)), xs, h, {==})
    case 0n Con{_, _}:
      Unit{}
    case 1n+(+p) Con{+s, +rest}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), R.den.defs(x, r, rest), z => Dat.is(Dr.Tab.data(1n+p, t, ss), r, all_data(z)), xs, h,
        +y => +ys => a => b => (+t1 = Cd.Val.is_data(y); {\{Dr.Dig.more: +ss2 => (+t2 = Dr.Syms.append(ss2, rest); \{Tuple: +ys2 => \{Tuple: p2 => e3 => (%Equal.sym(Bool, t1, all_data(ys2), e3) : Dat.is(Dr.Tab.data(p, t, t2), r, Bool.and(_, all_data(ys))); (%append.data(ys2, ys) : Dat.is(Dr.Tab.data(p, t, t2), r, _); dat.all(p, t2, t, x, env, r, tb, Cd.Val.append(ys2, ys), Sy.syms.append(ss2, rest, R.Cx.defs(x), r, ys2, ys, p2, b)))); \{}}; \{}}); \{Dr.Dig.no: h3 => (%Equal.sym(Bool, t1, False{}, h3) : K.No(Bool.and(_, all_data(ys))); {==}); \{Dr.Dig.ask: _ => \{Tuple: w => \{Tuple: p2 => e3 => (w, (p2, (%e3 : K.No(Bool.and(Bool.and(t1, all_data(ys)), Bool.not(_))); By.bool(t1, a2 => K.No(Bool.and(Bool.and(a2, all_data(ys)), Bool.not(a2))), By.bool(all_data(ys), b2 => K.No(Bool.and(b2, False{})), {==}, {==}), {==})))); \{}}; \{}}; \{}}}} : @d2: Dr.Dig -> @h3: Dig.is(d2, R.Cx.defs(x), r, t1) -> Dat.is(Dr.Dig.then(d2, more => Dr.Tab.data(p, t, Dr.Syms.append(more, rest))), r, Bool.and(t1, all_data(ys)))}(Dr.Look.dig(Dr.Tab.look(t, s)), {\{Dr.Look.imm: +u => h2 => By.bool(Fl.Val.is_data(u), d => @e2: {d == t1 : Bool} -> Dig.is(Dr.Dig.if(d), R.Cx.defs(x), r, t1), e2 => (Cd.Val.nil{}, ({==}, Equal.sym(Bool, True{}, t1, e2))), e2 => Equal.sym(Bool, False{}, t1, e2))(V.val.data(R.Cx.env(x), u, y, V.val.imm(R.Cx.env(x), u, y, h2))); \{Dr.Look.nam: i => e => \{Tuple: _ => \{Tuple: k => m => ent.dig(e, i, x, env, r, y, k, m); \{}}; \{}}; \{Dr.Look.con: _ => _ => \{Tuple: y2 => \{Tuple: z2 => \{Tuple: e => _ => (%Equal.sym(Cd.Val, y, Cd.Val.con{y2, z2}, e) : K.No(Cd.Val.is_data(_)); {==}); \{}}; \{}}; \{}}; \{}}}} : @l2: Dr.Look -> @h2: T.Look.is(l2, s, x, env, r, y) -> Dig.is(Dr.Look.dig(l2), R.Cx.defs(x), r, t1)}(Dr.Tab.look(t, s), T.look.ok(t, x, env, r, tb, s, y, a)))))
