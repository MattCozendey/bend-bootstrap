# Drive, codes: Data
# ==================
#
# Whether a value is Data, as the optimizer sees it (Dr.Tab.data): it looks into what it
# knows, up to a name whose value only the program has.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
# the laws of other packages that the proofs use are filled in these files
import ./tab_names.bend as Tn
import ./val_imm.bend as Vi
import ./val_den.bend as Vd

# Lists
# -----

# all values of the list xs are Data
def all_data(xs: Cd.Val) -> Bool:
  match xs:
    case Cd.Val.con{a, b}:
      Bool.and(Cd.Val.is_data(a), all_data(b))
    case _:
      True{}

def and.assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def append.data(xs: Cd.Val, +ys: Cd.Val) -> {all_data(Cd.Val.append(xs, ys)) == Bool.and(all_data(xs), all_data(ys)) : Bool}:
  match xs:
    case Cd.Val.con{+a, +b}:
      Equal.trans(Bool, Bool.and(Cd.Val.is_data(a), all_data(Cd.Val.append(b, ys))), Bool.and(Cd.Val.is_data(a), Bool.and(all_data(b), all_data(ys))), Bool.and(Bool.and(Cd.Val.is_data(a), all_data(b)), all_data(ys)),
        Equal.cong(Bool, Bool, z => Bool.and(Cd.Val.is_data(a), z), all_data(Cd.Val.append(b, ys)), Bool.and(all_data(b), all_data(ys)), append.data(b, ys)),
        Equal.sym(Bool, Bool.and(Bool.and(Cd.Val.is_data(a), all_data(b)), all_data(ys)), Bool.and(Cd.Val.is_data(a), Bool.and(all_data(b), all_data(ys))), and.assoc(Cd.Val.is_data(a), all_data(b), all_data(ys))))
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

def and.true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.data(+v: Cd.Val) -> {all_data(Sy.one(v)) == Cd.Val.is_data(v) : Bool}:
  and.true(Cd.Val.is_data(v))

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

# pairs with live first components, which end with the label ()
def end.data(ok: Bool, -k: List<&2, Word(8n)>, -xs: Cd.Val, h: R.Is(Cd.Val.fields.end(ok), xs)) -> {Cd.Val.is_data(Cd.Val.lab{k}) == all_data(xs) : Bool}:
  match ok:
    case True{}:
      Sy.is.use(Cd.Val.nil{}, z => {True{} == all_data(z) : Bool}, xs, h, {==})
    case False{}:
      Sy.no.use({True{} == all_data(xs) : Bool}, xs, h)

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
      end.data(Cd.Val.is_unit(Cd.Val.lab{k}), k, xs, h)
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      con.data(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b), Cd.Val.is_data(b), xs, h, ys => e => fields.data(p, b, ys, e))
    case 0n Cd.Val.rfl{}:
      Sy.no.use({True{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.opq{}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.tup{+q, +a, +b}:
      Sy.no.use({Cd.Val.is_data(Cd.Val.tup{q, a, b}) == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.fun{_, _, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.exp{_, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.pap{_, _, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.nil{}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 0n Cd.Val.con{_, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.lab{_}:
      Sy.no.use({True{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.rfl{}:
      Sy.no.use({True{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.opq{}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.fun{_, _, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.exp{_, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.pap{_, _, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.nil{}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)
    case 1n+_ Cd.Val.con{_, _}:
      Sy.no.use({False{} == all_data(xs) : Bool}, xs, h)

# What the optimizer sees
# -----------------------

# what it says of a value that is Data or not (b)
def Dig.is(d: Dr.Dig, -kd: List<&2, Cd.Def>, -r: D.Rho(), -b: Bool) -> Data:
  match d:
    case Dr.Dig.more{ss}:
      Sigma<&2, &2, Cd.Val, ys => R.P2(R.Is(D.Syms.den(kd, r, ss), ys), {b == all_data(ys) : Bool})>
    case Dr.Dig.no{}:
      {b == False{} : Bool}
    case Dr.Dig.ask{i}:
      Sigma<&2, &2, Cd.Val, w => R.P2(R.Is(D.Rho.at(r, i), w), {b == Cd.Val.is_data(w) : Bool})>

def dig.if(d: Bool, -kd: List<&2, Cd.Def>, -r: D.Rho(), -b: Bool, e: {d == b : Bool}) -> Dig.is(Dr.Dig.if(d), kd, r, b):
  match d:
    case True{}:
      (Cd.Val.nil{}, ({==}, Equal.sym(Bool, True{}, b, e)))
    case False{}:
      Equal.sym(Bool, False{}, b, e)

def dig.pair(dead: Bool, +a: Dr.Sym, +b: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +y: Cd.Val, +z: Cd.Val, i: R.Is(D.Sym.den(kd, r, a), y), j: R.Is(D.Sym.den(kd, r, b), z)) ->
  Dig.is(Dr.Dig.pair(dead, a, b), kd, r, Bool.and(Bool.or(dead, Cd.Val.is_data(y)), Cd.Val.is_data(z))):
  match dead:
    case True{}:
      (Sy.one(z), (Sy.syms.one(b, kd, r, z, j), Equal.sym(Bool, all_data(Sy.one(z)), Cd.Val.is_data(z), one.data(z))))
    case False{}:
      (Sy.two(y, z), (Sy.syms.two(a, b, kd, r, y, z, i, j), Equal.cong(Bool, Bool, u => Bool.and(Cd.Val.is_data(y), u), Cd.Val.is_data(z), all_data(Sy.one(z)), Equal.sym(Bool, all_data(Sy.one(z)), Cd.Val.is_data(z), one.data(z)))))

def row.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Row.den(m), x), f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> G(D.K.row(ys))) -> G(x):
  match m:
    case Some{+ys}:
      Vk.when.use(Ks.Val.are_terms(ys), u => Some{D.K.row(ys)}, G(x), x, h, t => e => Sy.is.use(D.K.row(ys), G, x, e, f(ys, {==})))
    case None{}:
      Sy.no.use(G(x), x, h)

# a value whose sort says that it is Data
def sort.data(-kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, h: R.True(Cd.Val.is_data(v))) -> Dig.is(Dr.Dig.more{Nil{}}, kd, r, Cd.Val.is_data(v)):
  (Cd.Val.nil{}, ({==}, h))

def sort.num(-t: Nt.Num, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, h: R.Sorted(Dr.Sort.num{t}, at, x, i, env, v)) -> Dig.is(Dr.Dig.more{Nil{}}, kd, r, Cd.Val.is_data(v)):
  (+z, p) = h
  (e, _) = p
  sort.data(kd, r, v, (%Equal.sym(Cd.Val, v, D.K.num(z), e) : R.True(Cd.Val.is_data(_)); V.num.data(z)))

# a value of which only its node is known
def node.dig(nd: Dr.Node, +i: Nat, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, k: R.Is(D.Rho.at(r, i), v), h: R.Known(nd, R.Cx.env(x), env, r, v)) ->
  Dig.is(Dr.Ent.dig(i, Dr.Ent{None{}, nd, Dr.Sort.any{}, None{}}), R.Cx.defs(x), r, Cd.Val.is_data(v)):
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => Dig.is(Dr.Dig.pair(Cd.Quan.is_dead(q), a, b), R.Cx.defs(x), r, Cd.Val.is_data(z)), v, h,
        y => z => p => q2 => t => dig.pair(Cd.Quan.is_dead(q), a, b, R.Cx.defs(x), r, y, z, p, q2))
    case Dr.Node.row{Con{+a, +as}}:
      row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => Dig.is(Dr.Dig.more{Con{a, as}}, R.Cx.defs(x), r, Cd.Val.is_data(z)), v, h, ys => p => (ys, (p, row.data(ys))))
    case Dr.Node.row{Nil{}}:
      Sy.no.use(Dig.is(Dr.Dig.more{Nil{}}, R.Cx.defs(x), r, Cd.Val.is_data(v)), v, h)
    case Dr.Node.ctor{+k, +as}:
      Vk.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, as), z => Dig.is(Dr.Dig.more{as}, R.Cx.defs(x), r, Cd.Val.is_data(z)), v, h, ys => p => t => (ys, (p, row.data(ys))))
    case Dr.Node.tail{+s, +n, Con{+a, +as}}:
      (_, q) = h
      (+xs, q2) = q
      (p, f) = q2
      (xs, (p, fields.data(1n+List.length(&2, Dr.Sym, as), v, xs, f)))
    case Dr.Node.tail{+s, +n, Nil{}}:
      Empty.absurd(Dig.is(Dr.Dig.more{Nil{}}, R.Cx.defs(x), r, Cd.Val.is_data(v)), h)
    case Dr.Node.fun{+d, +f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, z => {Cd.Val.is_data(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +p}:
      Vk.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{j, d, z}, z => {Cd.Val.is_data(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => {Cd.Val.is_data(z) == False{} : Bool}, v, h, ys => p => {==})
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
    case Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.any{}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.any{}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.tup{+q, +a, +b}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.tup{+q, +a, +b}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.tup{+q, +a, +b}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tup{q, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.tup{+q, +a, +b}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tup{q, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.row{+as}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.row{+as}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.row{+as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.row{as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.row{+as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.row{as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.ctor{+k, +as}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.ctor{+k, +as}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.ctor{+k, +as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.ctor{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.ctor{+k, +as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.ctor{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.norm{+a}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.norm{+a}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.norm{+a}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.norm{a}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.norm{+a}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.norm{a}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.view{+k, +as}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.view{+k, +as}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.view{+k, +as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.view{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.view{+k, +as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.view{k, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.two{+l, +a, +b}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.two{+l, +a, +b}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.two{+l, +a, +b}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.two{l, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.two{+l, +a, +b}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.two{l, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.fun{+d, +f, +vs}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.fun{+d, +f, +vs}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.fun{+d, +f, +vs}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.fun{d, f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.fun{+d, +f, +vs}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.fun{d, f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.pap{+k, +d, +p}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.pap{+k, +d, +p}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.pap{+k, +d, +p}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pap{k, d, p}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.pap{+k, +d, +p}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pap{k, d, p}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.exp{+f, +vs}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.exp{+f, +vs}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.exp{+f, +vs}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.exp{f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.exp{+f, +vs}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.exp{f, vs}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.part{+s, +f, +j}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.part{+s, +f, +j}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.part{+s, +f, +j}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.part{s, f, j}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.part{+s, +f, +j}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.part{s, f, j}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.rest{+s, +n}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.rest{+s, +n}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.rest{+s, +n}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.rest{s, n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.rest{+s, +n}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.rest{s, n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.tail{+s, +n, +as}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.tail{+s, +n, +as}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.tail{+s, +n, +as}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tail{s, n, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.tail{+s, +n, +as}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.tail{s, n, as}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.open{+n}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.open{+n}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.open{+n}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.open{n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.open{+n}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.open{n}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.prim{+p, +a, +b}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.prim{+p, +a, +b}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.prim{+p, +a, +b}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.prim{p, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.prim{+p, +a, +b}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.prim{p, a, b}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.pick{+o, +a, +b, +s, +t}, Dr.Sort.data{}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.data(R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.pick{+o, +a, +b, +s, +t}, Dr.Sort.num{+u}, _}:
      (_, (_, (_, (s, _)))) = h
      sort.num(u, at, x, i, env, R.Cx.defs(x), r, v, s)
    case Dr.Ent{+at, Dr.Node.pick{+o, +a, +b, +s, +t}, Dr.Sort.any{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pick{o, a, b, s, t}, i, x, env, r, v, w0, n0)
    case Dr.Ent{+at, Dr.Node.pick{+o, +a, +b, +s, +t}, Dr.Sort.free{}, _}:
      (_, (_, (n0, _))) = h
      node.dig(Dr.Node.pick{o, a, b, s, t}, i, x, env, r, v, w0, n0)

# what the optimizer sees of the symbol s, which stands for v
def look.dig(l: Dr.Look, -s: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, h: T.Look.is(l, s, x, env, r, v)) -> Dig.is(Dr.Look.dig(l), R.Cx.defs(x), r, Cd.Val.is_data(v)):
  match l:
    case Dr.Look.imm{+u}:
      dig.if(Fl.Val.is_data(u), R.Cx.defs(x), r, Cd.Val.is_data(v), V.val.data(R.Cx.env(x), u, v, V.val.imm(R.Cx.env(x), u, v, h)))
    case Dr.Look.nam{+i, +e}:
      (_, q) = h
      (k, m) = q
      ent.dig(e, i, x, env, r, v, k, m)
    case Dr.Look.con{_, _}:
      (+y, q) = h
      (+z, p) = q
      (e, _) = p
      %Equal.sym(Cd.Val, v, Cd.Val.con{y, z}, e) : {Cd.Val.is_data(_) == False{} : Bool}
      {==}

# Whether some values are Data
# ----------------------------

# what d says when all values are Data or not (b)
def Dat.is(d: Dr.Dat, -r: D.Rho(), -b: Bool) -> Data:
  match d:
    case Dr.Dat.yes{}:
      {b == True{} : Bool}
    case Dr.Dat.no{}:
      {b == False{} : Bool}
    # a value that must be Data when they all are
    case Dr.Dat.ask{i}:
      Sigma<&2, &2, Cd.Val, w => R.P2(R.Is(D.Rho.at(r, i), w), {Bool.and(b, Bool.not(Cd.Val.is_data(w))) == False{} : Bool})>
    case Dr.Dat.far{}:
      Unit

def or.off(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def and.not(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), Bool.not(a)) == False{} : Bool}:
  match a:
    case True{}:
      or.off(b)
    case False{}:
      {==}

def dig.then(d: Dr.Dig, -next: List<&2, Dr.Sym> -> Dr.Dat, -kd: List<&2, Cd.Def>, -r: D.Rho(), +a: Bool, +b: Bool, h: Dig.is(d, kd, r, a),
  f: @+ss: List<&2, Dr.Sym> -> @+ys: Cd.Val -> @+p: R.Is(D.Syms.den(kd, r, ss), ys) -> Dat.is(next(ss), r, Bool.and(all_data(ys), b))) -> Dat.is(Dr.Dig.then(d, next), r, Bool.and(a, b)):
  match d:
    case Dr.Dig.more{+ss}:
      (+ys, q) = h
      (p, e) = q
      %Equal.sym(Bool, a, all_data(ys), e) : Dat.is(next(ss), r, Bool.and(_, b))
      f(ss, ys, p)
    case Dr.Dig.no{}:
      %Equal.sym(Bool, a, False{}, h) : {Bool.and(_, b) == False{} : Bool}
      {==}
    case Dr.Dig.ask{+i}:
      (+w, q) = h
      (p, e) = q
      (w, (p, (%e : {Bool.and(Bool.and(a, b), Bool.not(_)) == False{} : Bool}; and.not(a, b))))

def dat.all(n: Nat, ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +xs: Cd.Val, h: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs)) -> Dat.is(Dr.Tab.data(n, t, ss), r, all_data(xs)):
  match n ss:
    case 0n Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {all_data(z) == True{} : Bool}, xs, h, {==})
    case 1n+_ Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {all_data(z) == True{} : Bool}, xs, h, {==})
    case 0n Con{_, _}:
      Unit{}
    case 1n+(+p) Con{+s, +rest}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, rest), z => Dat.is(Dr.Tab.data(1n+p, t, Con{s, rest}), r, all_data(z)), xs, h,
        y => ys => a => b => dig.then(Dr.Look.dig(Dr.Tab.look(t, s)), more => Dr.Tab.data(p, t, Dr.Syms.append(more, rest)), R.Cx.defs(x), r, Cd.Val.is_data(y), all_data(ys),
          look.dig(Dr.Tab.look(t, s), s, x, env, r, y, T.look.ok(t, x, env, r, tb, s, y, a)),
          us => zs => q => (%append.data(zs, ys) : Dat.is(Dr.Tab.data(p, t, Dr.Syms.append(us, rest)), r, _); dat.all(p, Dr.Syms.append(us, rest), t, x, env, r, tb, Cd.Val.append(zs, ys), Sy.syms.append(us, rest, R.Cx.defs(x), r, zs, ys, q, b)))))
