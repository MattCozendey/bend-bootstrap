# Drive, codes: a split that looks for a constructor
# ==================================================
#
# When the first component must be a label, the program looks for a constructor at once
# (Dr.St.norm). Where the value is none, K is stuck some steps later.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/vals.bend as Vl
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./test_ent.bend as En
import ./test_norm.bend as No
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_rfl.bend as Rf

# The code after the split
# ------------------------

# the code that makes two environments and then looks for the label j of the level i
def looks(a1: Cd.Atom, b1: Cd.Atom, a2: Cd.Atom, b2: Cd.Atom, i: Nat, j: List<&2, Word(8n)>, h: Cd.Code, m: Cd.Code) -> Cd.Code:
  Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}}

def Finds(-l: Nat, -G: Cd.Code -> Type) -> Type:
  @+a1: Cd.Atom -> @+b1: Cd.Atom -> @+a2: Cd.Atom -> @+b2: Cd.Atom -> @+i: Nat -> @+j: List<&2, Word(8n)> -> @+h: Cd.Code -> @+m: Cd.Code -> @+e: R.True(Nat.is_eq(i, l)) -> G(looks(a1, b1, a2, b2, i, j, h, m))

def looks.at(a: Cd.Atom, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, -l: Nat, -G: Cd.Code -> Type,
  e: R.True(Dr.Code.is_mat(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}, l)), f: Finds(l, G)) -> G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{a, j, h, m}}}):
  match a:
    case Cd.Atom.loc{+i}:
      f(a1, b1, a2, b2, i, j, h, m, e)
    case Cd.Atom.lab{k}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.lab{k}, j, h, m}}}), e)
    case Cd.Atom.rfl{}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.rfl{}, j, h, m}}}), e)
    case Cd.Atom.opq{}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.opq{}, j, h, m}}}), e)
    case Cd.Atom.nil{}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.nil{}, j, h, m}}}), e)
    case Cd.Atom.glo{k}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.glo{k}, j, h, m}}}), e)
    case Cd.Atom.bad{}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.bad{}, j, h, m}}}), e)

def looks.mat(c: Cd.Code, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, -l: Nat, -G: Cd.Code -> Type, e: R.True(Dr.Code.is_mat(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, c}}, l)), f: Finds(l, G)) ->
  G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, c}}):
  match c:
    case Cd.Code.mat{+a, +j, +h, +m}:
      looks.at(a, a1, b1, a2, b2, j, h, m, l, G, e, f)
    case Cd.Code.ret{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.ret{z0}}}), e)
    case Cd.Code.lit{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.lit{z0}}}), e)
    case Cd.Code.eval{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.eval{z0}}}), e)
    case Cd.Code.app{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.app{z0, z1, z2}}}), e)
    case Cd.Code.apply{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.apply{z0, z1, z2}}}), e)
    case Cd.Code.call{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.call{z0, z1}}}), e)
    case Cd.Code.jump{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.jump{z0}}}), e)
    case Cd.Code.push{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.push{z0, z1, z2}}}), e)
    case Cd.Code.tup{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.tup{z0, z1, z2, z3}}}), e)
    case Cd.Code.con{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.con{z0, z1, z2}}}), e)
    case Cd.Code.clo{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.clo{z0, z1, z2, z3}}}), e)
    case Cd.Code.exp{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.exp{z0, z1, z2}}}), e)
    case Cd.Code.pap{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.pap{z0, z1, z2, z3}}}), e)
    case Cd.Code.open{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.open{z0, z1}}}), e)
    case Cd.Code.split{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.split{z0, z1, z2}}}), e)
    case Cd.Code.unpair{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.unpair{z0, z1}}}), e)
    case Cd.Code.data{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.data{z0, z1}}}), e)
    case Cd.Code.case{z0, z1, z2, z3, z4}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.case{z0, z1, z2, z3, z4}}}), e)
    case Cd.Code.rfl{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.rfl{z0, z1}}}), e)
    case Cd.Code.min{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.min{z0, z1}}}), e)
    case Cd.Code.cut{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.cut{z0, z1}}}), e)
    case Cd.Code.more{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.more{z0, z1, z2}}}), e)
    case Cd.Code.stuck{}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.con{a2, b2, Cd.Code.stuck{}}}), e)

def looks.con(c: Cd.Code, +a1: Cd.Atom, +b1: Cd.Atom, -l: Nat, -G: Cd.Code -> Type, e: R.True(Dr.Code.is_mat(Cd.Code.con{a1, b1, c}, l)), f: Finds(l, G)) -> G(Cd.Code.con{a1, b1, c}):
  match c:
    case Cd.Code.con{+a2, +b2, +d}:
      looks.mat(d, a1, b1, a2, b2, l, G, e, f)
    case Cd.Code.ret{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.ret{z0}}), e)
    case Cd.Code.lit{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.lit{z0}}), e)
    case Cd.Code.eval{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.eval{z0}}), e)
    case Cd.Code.app{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.app{z0, z1, z2}}), e)
    case Cd.Code.apply{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.apply{z0, z1, z2}}), e)
    case Cd.Code.call{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.call{z0, z1}}), e)
    case Cd.Code.jump{z0}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.jump{z0}}), e)
    case Cd.Code.push{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.push{z0, z1, z2}}), e)
    case Cd.Code.tup{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.tup{z0, z1, z2, z3}}), e)
    case Cd.Code.clo{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.clo{z0, z1, z2, z3}}), e)
    case Cd.Code.exp{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.exp{z0, z1, z2}}), e)
    case Cd.Code.pap{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.pap{z0, z1, z2, z3}}), e)
    case Cd.Code.open{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.open{z0, z1}}), e)
    case Cd.Code.split{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.split{z0, z1, z2}}), e)
    case Cd.Code.unpair{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.unpair{z0, z1}}), e)
    case Cd.Code.data{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.data{z0, z1}}), e)
    case Cd.Code.mat{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.mat{z0, z1, z2, z3}}), e)
    case Cd.Code.case{z0, z1, z2, z3, z4}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.case{z0, z1, z2, z3, z4}}), e)
    case Cd.Code.rfl{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.rfl{z0, z1}}), e)
    case Cd.Code.min{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.min{z0, z1}}), e)
    case Cd.Code.cut{z0, z1}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.cut{z0, z1}}), e)
    case Cd.Code.more{z0, z1, z2}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.more{z0, z1, z2}}), e)
    case Cd.Code.stuck{}:
      K.ff(G(Cd.Code.con{a1, b1, Cd.Code.stuck{}}), e)

def looks.use(c: Cd.Code, -l: Nat, -G: Cd.Code -> Type, e: R.True(Dr.Code.is_mat(c, l)), f: Finds(l, G)) -> G(c):
  match c:
    case Cd.Code.con{+a1, +b1, +d}:
      looks.con(d, a1, b1, l, G, e, f)
    case Cd.Code.ret{z0}:
      K.ff(G(Cd.Code.ret{z0}), e)
    case Cd.Code.lit{z0}:
      K.ff(G(Cd.Code.lit{z0}), e)
    case Cd.Code.eval{z0}:
      K.ff(G(Cd.Code.eval{z0}), e)
    case Cd.Code.app{z0, z1, z2}:
      K.ff(G(Cd.Code.app{z0, z1, z2}), e)
    case Cd.Code.apply{z0, z1, z2}:
      K.ff(G(Cd.Code.apply{z0, z1, z2}), e)
    case Cd.Code.call{z0, z1}:
      K.ff(G(Cd.Code.call{z0, z1}), e)
    case Cd.Code.jump{z0}:
      K.ff(G(Cd.Code.jump{z0}), e)
    case Cd.Code.push{z0, z1, z2}:
      K.ff(G(Cd.Code.push{z0, z1, z2}), e)
    case Cd.Code.tup{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.tup{z0, z1, z2, z3}), e)
    case Cd.Code.clo{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.clo{z0, z1, z2, z3}), e)
    case Cd.Code.exp{z0, z1, z2}:
      K.ff(G(Cd.Code.exp{z0, z1, z2}), e)
    case Cd.Code.pap{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.pap{z0, z1, z2, z3}), e)
    case Cd.Code.open{z0, z1}:
      K.ff(G(Cd.Code.open{z0, z1}), e)
    case Cd.Code.split{z0, z1, z2}:
      K.ff(G(Cd.Code.split{z0, z1, z2}), e)
    case Cd.Code.unpair{z0, z1}:
      K.ff(G(Cd.Code.unpair{z0, z1}), e)
    case Cd.Code.data{z0, z1}:
      K.ff(G(Cd.Code.data{z0, z1}), e)
    case Cd.Code.mat{z0, z1, z2, z3}:
      K.ff(G(Cd.Code.mat{z0, z1, z2, z3}), e)
    case Cd.Code.case{z0, z1, z2, z3, z4}:
      K.ff(G(Cd.Code.case{z0, z1, z2, z3, z4}), e)
    case Cd.Code.rfl{z0, z1}:
      K.ff(G(Cd.Code.rfl{z0, z1}), e)
    case Cd.Code.min{z0, z1}:
      K.ff(G(Cd.Code.min{z0, z1}), e)
    case Cd.Code.cut{z0, z1}:
      K.ff(G(Cd.Code.cut{z0, z1}), e)
    case Cd.Code.more{z0, z1, z2}:
      K.ff(G(Cd.Code.more{z0, z1, z2}), e)
    case Cd.Code.stuck{}:
      K.ff(G(Cd.Code.stuck{}), e)

# Values
# ------

def is_lab(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.lab{_}:
      True{}
    case _:
      False{}

def mat.off(v: Cd.Val, -j: List<&2, Word(8n)>, -h: Cd.Code, -m: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, n: {is_lab(v) == False{} : Bool}) -> {Cd.Step.mat(v, j, h, m, e, fs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.lab{k}:
      K.ft({Cd.Step.mat(Cd.Val.lab{k}, j, h, m, e, fs) == Cd.Step.stuck{} : Cd.Step}, n)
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

def view.q1(y: Cd.Val, -z: Cd.Val, h: {R.K.view(Cd.Val.tup{Bk.Quan.Q1{}, y, z}) == None{} : Maybe<&2, R.Ctor>}) -> {is_lab(y) == False{} : Bool}:
  match y:
    case Cd.Val.lab{k}:
      Ki.some.none(R.Ctor, {True{} == False{} : Bool}, R.Ctor{k, z}, h)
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

def view.q2(y: Cd.Val, -z: Cd.Val, h: {R.K.view(Cd.Val.tup{Bk.Quan.Q2{}, y, z}) == None{} : Maybe<&2, R.Ctor>}) -> {is_lab(y) == False{} : Bool}:
  match y:
    case Cd.Val.lab{k}:
      Ki.some.none(R.Ctor, {True{} == False{} : Bool}, R.Ctor{k, z}, h)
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

def nat.eq(a: Nat, b: Nat, h: R.True(Nat.is_eq(a, b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat.eq(p, q, h))

# an environment has as many values as symbols
def syms.len(e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -xs: Cd.Val, h: R.Is(D.Syms.den(kd, r, e), xs)) -> {Vl.len(xs) == List.length(&2, Dr.Sym, e) : Nat}:
  match e:
    case Nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {Vl.len(z) == 0n : Nat}, xs, h, {==})
    case Con{+s, +rest}:
      Sy.con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => {Vl.len(z) == 1n+List.length(&2, Dr.Sym, rest) : Nat}, xs, h,
        y => ys => a => b => Equal.cong(Nat, Nat, n => 1n+n, Vl.len(ys), List.length(&2, Dr.Sym, rest), syms.len(rest, kd, r, ys, b)))

# The run of K
# ------------

# K looks for a label at y, which is none
def mat.run(+x: R.Cx, +n: Nat, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +i: Nat, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +y: Cd.Val, +z: Cd.Val, +l: {Vl.len(xs) == i : Nat},
  +nl: {is_lab(y) == False{} : Bool}, +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{looks(a1, b1, a2, b2, i, j, h, m), Cd.Val.snoc(Cd.Val.snoc(xs, y), z), gs}} : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  +X = Cd.Val.snoc(Cd.Val.snoc(xs, y), z)
  Se.with2.use(Cd.Atom.val(R.Cx.defs(x), X, a1), Cd.Atom.val(R.Cx.defs(x), X, b1), u => w => Cd.Step.next{Cd.State{Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}, Cd.Val.snoc(X, Cd.Val.con{u, w}), gs}}, R.Cx.at(x, 1n+n), R.Stuck(x),
    Ru.at.next(x, n, Cd.State{looks(a1, b1, a2, b2, i, j, h, m), X, gs}, k), f1,
    u => w => _ => _ => k1 => Se.with2.use(Cd.Atom.val(R.Cx.defs(x), Cd.Val.snoc(X, Cd.Val.con{u, w}), a2), Cd.Atom.val(R.Cx.defs(x), Cd.Val.snoc(X, Cd.Val.con{u, w}), b2),
      u2 => w2 => Cd.Step.next{Cd.State{Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs}}, R.Cx.at(x, 2n+n), R.Stuck(x),
      Ru.at.next(x, 1n+n, Cd.State{Cd.Code.con{a2, b2, Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}}, Cd.Val.snoc(X, Cd.Val.con{u, w}), gs}, k1), f2,
      u2 => w2 => _ => _ => k2 => (3n+n, Equal.trans(Cd.Step, R.Cx.at(x, 3n+n),
        Cd.Step.with(Cd.Val.at(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), i), v => Cd.Step.mat(v, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs)), Cd.Step.stuck{},
        Ru.at.next(x, 2n+n, Cd.State{Cd.Code.mat{Cd.Atom.loc{i}, j, h, m}, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs}, k2),
        (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.at(Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), i), Some{y},
            Vl.at.old(Cd.Val.snoc(X, Cd.Val.con{u, w}), i, Cd.Val.con{u2, w2}, y, Vl.at.old(X, i, Cd.Val.con{u, w}, y, Vl.at.old(Cd.Val.snoc(xs, y), i, z, y, Vl.at.new2(xs, y, i, l))))) :
          {Cd.Step.with(_, v => Cd.Step.mat(v, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs)) == Cd.Step.stuck{} : Cd.Step};
          mat.off(y, j, h, m, Cd.Val.snoc(Cd.Val.snoc(X, Cd.Val.con{u, w}), Cd.Val.con{u2, w2}), gs, nl))))))

# the value v, which is no constructor, does not get through a split that looks for one
def find.stuck(v: Cd.Val, +x: R.Cx, +n: Nat, +a1: Cd.Atom, +b1: Cd.Atom, +a2: Cd.Atom, +b2: Cd.Atom, +i: Nat, +j: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +l: {Vl.len(xs) == i : Nat},
  nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, looks(a1, b1, a2, b2, i, j, h, m), xs, gs) : Cd.Step}, f1: R.Fine(x, 1n+n), +f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      (n, k)
    case Cd.Val.tup{Bk.Quan.Q1{}, +y, +z}:
      mat.run(x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, y, z, l, view.q1(y, z, nv), k, f1, f2)
    case Cd.Val.tup{Bk.Quan.Q2{}, +y, +z}:
      mat.run(x, n, a1, b1, a2, b2, i, j, h, m, xs, gs, y, z, l, view.q2(y, z, nv), k, f1, f2)
    case Cd.Val.lab{_}:
      (n, k)
    case Cd.Val.rfl{}:
      (n, k)
    case Cd.Val.opq{}:
      (n, k)
    case Cd.Val.fun{_, _, _}:
      (n, k)
    case Cd.Val.exp{_, _}:
      (n, k)
    case Cd.Val.pap{_, _, _}:
      (n, k)
    case Cd.Val.nil{}:
      (n, k)
    case Cd.Val.con{_, _}:
      (n, k)

def split.stuck(+c2: Cd.Code, +e: List<&2, Dr.Sym>, +x: R.Cx, +r: D.Rho(), +n: Nat, +v: Cd.Val, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), w: R.True(Dr.Code.is_mat(c2, List.length(&2, Dr.Sym, e))),
  nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, c2, xs, gs) : Cd.Step}, f1: R.Fine(x, 1n+n), f2: R.Fine(x, 2n+n)) -> R.Stuck(x):
  looks.use(c2, List.length(&2, Dr.Sym, e), c => @k: {R.Cx.at(x, n) == Cd.Step.split(False{}, v, c, xs, gs) : Cd.Step} -> R.Stuck(x), w,
    a1 => b1 => a2 => b2 => i => j => h => m => q => k => find.stuck(v, x, n, a1, b1, a2, b2, i, j, h, m, xs, gs,
      Equal.trans(Nat, Vl.len(xs), List.length(&2, Dr.Sym, e), i, syms.len(e, R.Cx.defs(x), r, xs, b), Equal.sym(Nat, i, List.length(&2, Dr.Sym, e), nat.eq(i, List.length(&2, Dr.Sym, e), q))), nv, k, f1, f2))(k)

# Functions and thunks
# --------------------

# a function is no constructor
def closure.view(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, R.Cx.env(x), env, r, v), c: {R.Node.is_closure(nd) == True{} : Bool}) -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}:
  match nd:
    case Dr.Node.fun{+d, +f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +a}:
      Vk.map.use(D.Sym.den(R.Cx.defs(x), r, a), z => Cd.Val.pap{j, d, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, ys => p => {==})
    case Dr.Node.any{}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.tup{q, a, b}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.row{as}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.ctor{k, as}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.norm{a}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.view{k, as}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.two{l, a, b}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.part{s, f, j}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.rest{s, n}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.tail{s, n, as}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.open{n}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.prim{p, a, b}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.pick{o, a, b, s, t}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)

# Dr.St.norm of a name whose value is no constructor
def norm.none(+e0: Dr.Ent, +i: Nat, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v),
  +ke: R.EntOk(e0, x, i, env, r, v), +nv: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, sk: R.Stuck(x)) -> R.Act.is(Dr.St.norm(e0, Dr.St{u, fs, t, o}, i), x, env):
  Ac.use.ok(e0, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env, r, n, h, (v, g),
    a => q => Lo.place.use(e0, a, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env), ke, q,
      w => p => d => tt => ((%Lo.ran.norm(a, env, w, p, tt) : R.Ran.is(_, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))));
          No.norm.ran(Fl.Val.norm(w), env, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), v, V.val.norm(R.Cx.env(x), w, v, d), _ => sk,
            y => ny => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, R.Right(Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), x, Fl.Val.snoc(env, y)),
              Rf.norm.view(y, R.Cx.env(x), v, ny), c => e => Ki.none.some(R.Ctor, R.Right(Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), x, Fl.Val.snoc(env, y)), c,
                Equal.trans(Maybe<&2, R.Ctor>, None{}, R.K.view(v), Some{c}, Equal.sym(Maybe<&2, R.Ctor>, R.K.view(v), None{}, nv), e))))),
        Ru.ever.none(x))))

# clo: whether the entry has a function or a thunk
def norm.if(clo: Bool, +e0: Dr.Ent, +i: Nat, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v),
  +ke: R.EntOk(e0, x, i, env, r, v), +c: {R.Node.is_closure(Dr.Ent.node(e0)) == clo : Bool}, f: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>} -> R.Stuck(x)) -> R.Act.is(Dr.St.norm(e0, Dr.St{u, fs, t, o}, i), x, env):
  match clo:
    case False{}:
      No.norm.ok(e0, i, u, fs, t, o, x, env, r, n, h, St.tab.of(u, fs, t, o, x, env, r, n, h), v, g, ke, c, f)
    case True{}:
      norm.none(e0, i, u, fs, t, o, x, env, r, n, h, v, g, ke, closure.view(Dr.Ent.node(e0), x, env, r, v, En.ent.known(e0, x, i, env, r, v, ke), c),
        f(closure.view(Dr.Ent.node(e0), x, env, r, v, En.ent.known(e0, x, i, env, r, v, ke), c)))
