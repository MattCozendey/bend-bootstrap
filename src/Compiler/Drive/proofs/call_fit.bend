# Calls: whether the arguments are numbers
# ========================================
#
# Dr.Args.fit says that the arguments of a call are numbers of the kinds that the operation
# takes, or which name must be built or tested first.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_sym.bend as Sy
import ./code_act.bend as Ac
import ./val_num.bend as Vn
import ./call_num.bend as Nu
import ./call_words.bend as Wo
import ./call_does.bend as Do

# Entries
# -------

# where the value that the optimizer sees is
def Look.place(l: Dr.Look) -> Maybe<&2, Fl.Atom>:
  match l:
    case Dr.Look.nam{_, e}:
      Ac.Ent.at(e)
    case Dr.Look.imm{v}:
      Some{Fl.Atom.imm{v}}
    case Dr.Look.con{_, _}:
      None{}

def place.of(-i: Nat, e: Dr.Ent) -> {Ac.Ent.at(e) == Look.place(Dr.Look.of(i, e)) : Maybe<&2, Fl.Atom>}:
  match e:
    case Dr.Ent{None{}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.loc{_}}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.any{}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.tup{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.row{_}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.ctor{_, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.norm{_}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.view{_, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.two{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.fun{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.pap{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.exp{_, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.part{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.rest{_, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.tail{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.open{_}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.prim{_, _, _}, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      {==}

# the entry of the name i is at the place that the optimizer sees
def place.at(+t: Dr.Tab, -s: Dr.Sym, +i: Nat, -l: Dr.Look, -a: Maybe<&2, Fl.Atom>, e: {s == Dr.Sym.nam{i} : Dr.Sym}, q: {Dr.Tab.look(t, s) == l : Dr.Look}, p: {Look.place(l) == a : Maybe<&2, Fl.Atom>}) ->
  {Ac.Ent.at(Dr.Tab.at(t, i)) == a : Maybe<&2, Fl.Atom>}:
  Equal.trans(Maybe<&2, Fl.Atom>, Ac.Ent.at(Dr.Tab.at(t, i)), Look.place(Dr.Look.of(i, Dr.Tab.at(t, i))), a, place.of(i, Dr.Tab.at(t, i)),
    Equal.trans(Maybe<&2, Fl.Atom>, Look.place(Dr.Tab.look(t, Dr.Sym.nam{i})), Look.place(l), a,
      Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, Dr.Sym.nam{i}), l, (%e : {Dr.Tab.look(t, _) == l : Dr.Look}; q)), p))

# One argument
# ------------

# the name i, which is at a, stands for a value that K held
def Asks(+t: Dr.Tab, +i: Nat, -a: Fl.Atom, -x: R.Cx, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, v => R.P3(R.Is(D.Rho.at(r, i), v), {Ac.Ent.at(Dr.Tab.at(t, i)) == Some{a} : Maybe<&2, Fl.Atom>}, Do.Big(v, x))>

# what f says of the value v, which the optimizer sees as l
def One(f: Dr.Fit, -l: Dr.Look, +t: Dr.Tab, -u: Nt.Num, -x: R.Cx, -r: D.Rho(), -v: Cd.Val) -> Data:
  match f:
    case Dr.Fit.ok{}:
      Sigma<&2, &2, Nt.Number, z => R.P3({v == D.K.num(z) : Cd.Val}, Vn.Of(z, u), Do.Lit(l, z))>
    case Dr.Fit.no{}:
      Unit
    case Dr.Fit.miss{i}:
      R.Named(r, i)
    case Dr.Fit.ask{i, _, a}:
      Asks(t, i, a, x, r)

def imm.fit(b: Bool, +w: Fl.Val, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -r: D.Rho(), +v: Cd.Val, h: R.Is(D.Imm.den(R.Cx.defs(x), w), v), e: {Fl.Val.is_num(u, w) == b : Bool}) -> One(Dr.Fit.if(b), Dr.Look.imm{w}, t, u, x, r, v):
  match b:
    case True{}:
      Ki.sig.use(Nt.Number, z => R.P2({w == Fl.Number.val(z) : Fl.Val}, Vn.Of(z, u)), One(Dr.Fit.ok{}, Dr.Look.imm{w}, t, u, x, r, v), Vn.is_num.val(u, w, e),
        z => p => Ki.p2.use({w == Fl.Number.val(z) : Fl.Val}, Vn.Of(z, u), One(Dr.Fit.ok{}, Dr.Look.imm{w}, t, u, x, r, v), p,
          q => k => (z, (Ki.some.inj(Cd.Val, v, D.K.num(z), Equal.trans(Maybe<&2, Cd.Val>, Some{v}, D.Imm.den(R.Cx.defs(x), w), Some{D.K.num(z)}, Equal.sym(Maybe<&2, Cd.Val>, D.Imm.den(R.Cx.defs(x), w), Some{v}, h),
            (%Equal.sym(Fl.Val, w, Fl.Number.val(z), q) : R.Is(D.Imm.den(R.Cx.defs(x), _), D.K.num(z)); Do.imm.num(R.Cx.defs(x), z)))), (k, q)))))
    case False{}:
      Unit{}

# a name whose sort says that it is a number of the kind w
def num.fit(b: Bool, +i: Nat, +e0: Dr.Ent, +t: Dr.Tab, +u: Nt.Num, +w: Nt.Num, -x: R.Cx, -r: D.Rho(), -v: Cd.Val, h: Sigma<&2, &2, Nt.Number, z => R.P2({v == D.K.num(z) : Cd.Val}, Vn.Of(z, w))>, e: {Nt.Num.is_eq(u, w) == b : Bool}) ->
  One(Dr.Fit.if(b), Dr.Look.nam{i, e0}, t, u, x, r, v):
  match b:
    case True{}:
      (+z, p) = h
      (q, k) = p
      (z, (q, ((%Equal.sym(Nt.Num, u, w, Vn.num.eq(u, w, e)) : Vn.Of(z, _); k), Unit{})))
    case False{}:
      Unit{}

def sorted.num(at: Maybe<&2, Fl.Atom>, -w: Nt.Num, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: R.Sorted(Dr.Sort.num{w}, at, x, i, env, v)) -> Sigma<&2, &2, Nt.Number, z => R.P2({v == D.K.num(z) : Cd.Val}, Vn.Of(z, w))>:
  (+z, p) = h
  (q, p2) = p
  (k, _) = p2
  (z, (q, k))

def one.fit(l: Dr.Look, +s: Dr.Sym, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val, h: T.Look.is(l, s, x, env, r, v), q: {Dr.Tab.look(t, s) == l : Dr.Look}, g: Do.Big(v, x)) -> One(Dr.Look.fit(l, u), l, t, u, x, r, v):
  match l:
    case Dr.Look.imm{+w}:
      imm.fit(Fl.Val.is_num(u, w), w, t, u, x, r, v, h, {==})
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, Dr.Sort.num{+w}, +up}}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (_, h5) = h4
      (so, _) = h5
      num.fit(Nt.Num.is_eq(u, w), i, Dr.Ent{at, nd, Dr.Sort.num{w}, up}, t, u, w, x, r, v, sorted.num(at, w, x, i, env, v, so), {==})
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.any{}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.any{}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tup{_, _, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tup{_, _, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.row{_}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.row{_}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.ctor{_, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.ctor{_, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.norm{_}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.norm{_}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.view{_, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.view{_, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.two{_, _, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.two{_, _, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, Dr.Sort.any{}, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, Dr.Sort.any{}, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, Dr.Sort.any{}, _}}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.part{_, _, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{_, _, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.rest{_, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.rest{_, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tail{_, _, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tail{_, _, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.open{_}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.open{_}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.prim{_, _, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.pick{_, _, _, _, _}, Dr.Sort.any{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pick{_, _, _, _, _}, Dr.Sort.any{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.any{}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.any{}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tup{_, _, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tup{_, _, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.row{_}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.row{_}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.ctor{_, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.ctor{_, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.norm{_}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.norm{_}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.view{_, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.view{_, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.two{_, _, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.two{_, _, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, Dr.Sort.free{}, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, Dr.Sort.free{}, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, Dr.Sort.free{}, _}}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.part{_, _, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{_, _, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.rest{_, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.rest{_, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tail{_, _, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tail{_, _, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.open{_}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.open{_}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.prim{_, _, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.pick{_, _, _, _, _}, Dr.Sort.free{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pick{_, _, _, _, _}, Dr.Sort.free{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.any{}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.any{}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tup{_, _, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tup{_, _, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.row{_}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.row{_}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.ctor{_, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.ctor{_, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.norm{_}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.norm{_}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.view{_, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.view{_, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.two{_, _, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.two{_, _, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, Dr.Sort.data{}, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, Dr.Sort.data{}, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, Dr.Sort.data{}, _}}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.part{_, _, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{_, _, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.rest{_, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.rest{_, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tail{_, _, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tail{_, _, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.open{_}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.open{_}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.prim{_, _, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.prim{_, _, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.pick{_, _, _, _, _}, Dr.Sort.data{}, _}}:
      (e, h1) = h
      (d, _) = h1
      (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), l, q)), g)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pick{_, _, _, _, _}, Dr.Sort.data{}, _}}:
      (_, h1) = h
      (d, _) = h1
      (v, d)
