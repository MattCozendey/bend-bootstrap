# frames in time: what stays
# ==========================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Bp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Flow/impl.bend as Fl
import ../group.bend as Gb
import ./hoist_spec.bend as H

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

def none.is(m: Hm(), h: T(Maybe.is_none(&2, Gb.Hoist, m))) -> {m == None{} : Hm()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ff({Some{x} == None{} : Hm()}, h)

# whether c names no frame that does something in t
def Code.is_still(c: Fl.Code, +t: Gb.Hoists()) -> Bool:
  match c:
    case Fl.Code.op{_, d}:
      Code.is_still(d, t)
    case Fl.Code.push{f, _, d}:
      Bool.and(Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(t, f)), Code.is_still(d, t))
    case Fl.Code.open{_, d}:
      Code.is_still(d, t)
    case Fl.Code.split{_, _, d}:
      Code.is_still(d, t)
    case Fl.Code.unpair{_, d}:
      Code.is_still(d, t)
    case Fl.Code.pair{_, _, d}:
      Code.is_still(d, t)
    case Fl.Code.data{_, d}:
      Code.is_still(d, t)
    case Fl.Code.rfl{_, d}:
      Code.is_still(d, t)
    case Fl.Code.norm{_, d}:
      Code.is_still(d, t)
    case Fl.Code.mat{_, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.arm{_, _, _, x, o, y}:
      Bool.and(Code.is_still(x, t), Bool.and(Code.is_still(o, t), Code.is_still(y, t)))
    case Fl.Code.more{_, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.num{_, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.test{_, _, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.len{_, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.at{_, _, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.put{_, _, _, _, x, y}:
      Bool.and(Code.is_still(x, t), Code.is_still(y, t))
    case Fl.Code.jump{f, _}:
      Maybe.is_none(&2, Gb.Hoist, Gb.Hoists.get(t, f))
    case _:
      True{}

def C(c: Fl.Code, +t: Gb.Hoists()) -> Fl.Code:
  Gb.Code.hoist(c, t)

def S(c: Fl.Code, +t: Gb.Hoists()) -> Bool:
  Code.is_still(c, t)

def Get(t: Gb.Hoists(), +f: Nt.Fn) -> Hm():
  Gb.Hoists.get(t, f)

def stay(c: Fl.Code, +t: Gb.Hoists(), +h: T(Code.is_still(c, t))) -> {Gb.Code.hoist(c, t) == c : Fl.Code}:
  match c:
    case Fl.Code.push{+f, +as, +d}:
      %Equal.sym(Hm(), Get(t, f), None{}, none.is(Get(t, f), K.and.l(Maybe.is_none(&2, Gb.Hoist, Get(t, f)), S(d, t), h))) : {Gb.Hoist.push(_, f, as, C(d, t)) == Fl.Code.push{f, as, d} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.push{f, as, z}, C(d, t), d, stay(d, t, K.and.r(Maybe.is_none(&2, Gb.Hoist, Get(t, f)), S(d, t), h)))
    case Fl.Code.jump{+f, +as}:
      %Equal.sym(Hm(), Get(t, f), None{}, none.is(Get(t, f), h)) : {Gb.Hoist.jump(_, f, as) == Fl.Code.jump{f, as} : Fl.Code}
      {==}
    case Fl.Code.arm{+a, +k, +n, +x, +o, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), Bool.and(S(o, t), S(y, t)), h))) : {Fl.Code.arm{a, k, n, _, C(o, t), C(y, t)} == Fl.Code.arm{a, k, n, x, o, y} : Fl.Code}
      %Equal.sym(Fl.Code, C(o, t), o, stay(o, t, K.and.l(S(o, t), S(y, t), K.and.r(S(x, t), Bool.and(S(o, t), S(y, t)), h)))) : {Fl.Code.arm{a, k, n, x, _, C(y, t)} == Fl.Code.arm{a, k, n, x, o, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.arm{a, k, n, x, o, z}, C(y, t), y, stay(y, t, K.and.r(S(o, t), S(y, t), K.and.r(S(x, t), Bool.and(S(o, t), S(y, t)), h))))
    case Fl.Code.open{+a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.open{a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.split{+q, +a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.split{q, a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.unpair{+a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.unpair{a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.pair{+q, +a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.pair{q, a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.data{+a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.data{a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.rfl{+a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.rfl{a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.norm{+a, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.norm{a, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.op{+o, +d}:
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.op{o, z}, C(d, t), d, stay(d, t, h))
    case Fl.Code.mat{+a, +k, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.mat{a, k, _, C(y, t)} == Fl.Code.mat{a, k, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.mat{a, k, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.more{+a, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.more{a, _, C(y, t)} == Fl.Code.more{a, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.more{a, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.num{+ty, +a, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.num{ty, a, _, C(y, t)} == Fl.Code.num{ty, a, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.num{ty, a, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.test{+r, +a, +b, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.test{r, a, b, _, C(y, t)} == Fl.Code.test{r, a, b, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.test{r, a, b, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.len{+a, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.len{a, _, C(y, t)} == Fl.Code.len{a, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.len{a, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.at{+a, +n, +i, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.at{a, n, i, _, C(y, t)} == Fl.Code.at{a, n, i, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.at{a, n, i, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.put{+a, +n, +i, +v, +x, +y}:
      %Equal.sym(Fl.Code, C(x, t), x, stay(x, t, K.and.l(S(x, t), S(y, t), h))) : {Fl.Code.put{a, n, i, v, _, C(y, t)} == Fl.Code.put{a, n, i, v, x, y} : Fl.Code}
      Equal.cong(Fl.Code, Fl.Code, z => Fl.Code.put{a, n, i, v, x, z}, C(y, t), y, stay(y, t, K.and.r(S(x, t), S(y, t), h)))
    case Fl.Code.ret{+a}:
      {==}
    case Fl.Code.eval{+a}:
      {==}
    case Fl.Code.app{+q, +a, +b}:
      {==}
    case Fl.Code.apply{+q, +a, +b}:
      {==}
    case Fl.Code.min{+a, +b}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def body.none(w: Fl.Way, +c: Fl.Code) -> {Gb.Body.hoist(w, None{}, c) == c : Fl.Code}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.fun{_}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}

# a block without an entry has only its code changed
def block.none(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +t: Gb.Hoists(), h: {Gb.Hoists.get(t, f) == None{} : Hm()}) -> {Gb.Block.hoist(Fl.Block{f, w, n, c}, t) == Fl.Block{f, w, n, Gb.Code.hoist(c, t)} : Fl.Block}:
  %Equal.sym(Hm(), Get(t, f), None{}, h) : {Fl.Block{f, w, n, Gb.Code.hoist(Gb.Body.hoist(w, _, c), t)} == Fl.Block{f, w, n, Gb.Code.hoist(c, t)} : Fl.Block}
  %Equal.sym(Fl.Code, Gb.Body.hoist(w, None{}, c), c, body.none(w, c)) : {Fl.Block{f, w, n, Gb.Code.hoist(_, t)} == Fl.Block{f, w, n, Gb.Code.hoist(c, t)} : Fl.Block}
  {==}

def block.stay(b: Fl.Block, +t: Gb.Hoists(), +h: T(H.Block.is_still(b, t))) -> {Gb.Block.hoist(b, t) == b : Fl.Block}:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      Equal.trans(Fl.Block, Gb.Block.hoist(Fl.Block{f, w, n, c}, t), Fl.Block{f, w, n, C(c, t)}, Fl.Block{f, w, n, c},
        block.none(f, w, n, c, t, none.is(Get(t, f), K.and.l(Maybe.is_none(&2, Gb.Hoist, Get(t, f)), S(c, t), h))),
        Equal.cong(Fl.Code, Fl.Block, z => Fl.Block{f, w, n, z}, C(c, t), c, stay(c, t, K.and.r(Maybe.is_none(&2, Gb.Hoist, Get(t, f)), S(c, t), h))))

# LAW: H.Blocks.stay
def blocks.stay() -> H.Blocks.stay():
  b => +t => h => block.stay(b, t, h)

# An empty table
# --------------

def E() -> Gb.Hoists():
  Bt.BitTree.none{}

def get.none(+f: Nt.Fn) -> {Gb.Hoists.get(E(), f) == None{} : Hm()}:
  %Equal.sym(Hm(), Bt.BitTree.get32(Gb.Hoist, E(), U32.from_nat(Sl.Fn.num(f))), None{}, Bp.get32.none(Gb.Hoist, U32.from_nat(Sl.Fn.num(f)))) : {Gb.Hoist.at(_, f) == None{} : Hm()}
  {==}

def is.none(+f: Nt.Fn) -> T(Maybe.is_none(&2, Gb.Hoist, Get(E(), f))):
  %Equal.sym(Hm(), Get(E(), f), None{}, get.none(f)) : T(Maybe.is_none(&2, Gb.Hoist, _))
  {==}

def still(c: Fl.Code) -> T(Code.is_still(c, E())):
  match c:
    case Fl.Code.push{+f, _, +d}:
      K.and.i(Maybe.is_none(&2, Gb.Hoist, Get(E(), f)), S(d, E()), is.none(f), still(d))
    case Fl.Code.jump{+f, _}:
      is.none(f)
    case Fl.Code.arm{_, _, _, +x, +o, +y}:
      K.and.i(S(x, E()), Bool.and(S(o, E()), S(y, E())), still(x), K.and.i(S(o, E()), S(y, E()), still(o), still(y)))
    case Fl.Code.open{+a, +d}:
      still(d)
    case Fl.Code.split{+q, +a, +d}:
      still(d)
    case Fl.Code.unpair{+a, +d}:
      still(d)
    case Fl.Code.pair{+q, +a, +d}:
      still(d)
    case Fl.Code.data{+a, +d}:
      still(d)
    case Fl.Code.rfl{+a, +d}:
      still(d)
    case Fl.Code.norm{+a, +d}:
      still(d)
    case Fl.Code.op{+o, +d}:
      still(d)
    case Fl.Code.mat{+a, +k, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.more{+a, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.num{+ty, +a, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.test{+r, +a, +b, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.len{+a, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.at{+a, +n, +i, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.put{+a, +n, +i, +v, +x, +y}:
      K.and.i(S(x, E()), S(y, E()), still(x), still(y))
    case Fl.Code.ret{+a}:
      {==}
    case Fl.Code.eval{+a}:
      {==}
    case Fl.Code.app{+q, +a, +b}:
      {==}
    case Fl.Code.apply{+q, +a, +b}:
      {==}
    case Fl.Code.min{+a, +b}:
      {==}
    case Fl.Code.stuck{}:
      {==}

# LAW: with an empty table each code stays
def code.empty(+c: Fl.Code) -> {Gb.Code.hoist(c, E()) == c : Fl.Code}:
  stay(c, E(), still(c))
